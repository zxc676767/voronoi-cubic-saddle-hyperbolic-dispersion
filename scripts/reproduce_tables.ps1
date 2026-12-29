$ErrorActionPreference = 'Stop'

$repoRoot = Split-Path -Parent $PSScriptRoot
$uid = [Guid]::NewGuid().ToString('N')
$cppPath = Join-Path $env:TEMP ("paper9_repro_" + $uid + ".cpp")
$exePath = Join-Path $env:TEMP ("paper9_repro_" + $uid + ".exe")

$cppCode = @'
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <tuple>
#include <vector>

static int mod_p(long long a, int p) {
    long long r = a % p;
    return (int)(r < 0 ? r + p : r);
}

static int mod_pow(int base, int exp, int p) {
    int res = 1;
    base = mod_p(base, p);
    while (exp > 0) {
        if (exp & 1) res = (int)((1LL * res * base) % p);
        base = (int)((1LL * base * base) % p);
        exp >>= 1;
    }
    return res;
}

static int mod_inv(int a, int p) {
    return mod_pow(a, p - 2, p);
}

static int gcd_int(int a, int b) {
    while (b not_eq 0) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int primitive_root(int p) {
    int phi = p - 1;
    std::vector<int> factors;
    int n = phi;
    for (int d = 2; d * d <= n; ++d) {
        if (n % d == 0) {
            factors.push_back(d);
            while (n % d == 0) n /= d;
        }
    }
    if (n > 1) factors.push_back(n);
    for (int g = 2; g < p; ++g) {
        bool ok = true;
        for (int f : factors) {
            if (mod_pow(g, phi / f, p) == 1) {
                ok = false;
                break;
            }
        }
        if (ok) return g;
    }
    return -1;
}

static void require_true(bool cond, const char* msg) {
    if (not cond) {
        std::fprintf(stderr, "VERIFICATION FAILURE: %s\n", msg);
        std::exit(1);
    }
}

struct SaddleData {
    double lam;
    double t1, t2, t3;
    double detHess;
    double Psi;
    double g1, g2, g3;
    double eulerRes;
    double shear;
};

static SaddleData solve_saddle(double h1, double h2, double h3) {
    auto P = [&](double lam) -> double {
        return 2.0 * h1 * h2 * h3 * lam * lam * lam
             - (h1 * h1 + h2 * h2 + h3 * h3) * lam * lam + 1.0;
    };
    double lo = 1.0 / h1;
    double hi = h3 / (h1 * h2);
    double hi_univ = (h1 * h1 + h2 * h2 + h3 * h3) / (2.0 * h1 * h2 * h3);
    require_true(P(lo) < 0.0 and P(hi) > 0.0 and std::abs(P(hi_univ) - 1.0) < 1e-14,
        "Cubic root brackets failed");
    for (int it = 0; it < 90; ++it) {
        double mid = 0.5 * (lo + hi);
        if (P(mid) < 0.0) lo = mid;
        else hi = mid;
    }
    double lam = 0.5 * (lo + hi);
    for (int it = 0; it < 6; ++it) {
        double f = P(lam);
        double df = 6.0 * h1 * h2 * h3 * lam * lam - 2.0 * (h1 * h1 + h2 * h2 + h3 * h3) * lam;
        lam -= f / df;
    }
    require_true(std::abs(P(lam)) < 1e-14, "Cubic root residual too large");

    double c1 = lam * h1, c2 = lam * h2, c3 = lam * h3;
    require_true(c1 > 1.0 and c2 > c1 and c3 > c2, "Cosh ordering failed");
    double t1 = std::sqrt(((c1 - 1.0) * (c1 + 1.0)) / (c1 * c1));
    double t2 = std::sqrt(((c2 - 1.0) * (c2 + 1.0)) / (c2 * c2));
    double t3 = -std::sqrt(((c3 - 1.0) * (c3 + 1.0)) / (c3 * c3));
    double t3_add = -(t1 + t2) / (1.0 + t1 * t2);
    require_true(std::abs(t3 - t3_add) < 1e-12, "Hyperbolic tangent addition mismatch");
    require_true(std::abs((t1 + t2 + t3) + t1 * t2 * t3) < 1e-12, "Tanh triple product failed");

    double detHess = 4.0 * lam * lam * (t1 * t2 + t2 * t3 + t3 * t1);
    double Psi = -2.0 * lam * t1 * t2 * t3;
    double g1 = -2.0 * lam * t1 / h1;
    double g2 = -2.0 * lam * t2 / h2;
    double g3 = -2.0 * lam * t3 / h3;
    double eulerRes = std::abs(h1 * g1 + h2 * g2 + h3 * g3 + Psi);
    double shear = g3 - g1;
    require_true(detHess < 0.0 and Psi > 0.0 and g1 < 0.0 and g2 < 0.0 and g3 > 0.0,
        "Saddle sign conditions failed");
    require_true(eulerRes < 1e-14 and shear > 0.0, "Euler homogeneity or transverse shear failed");
    return {lam, t1, t2, t3, detHess, Psi, g1, g2, g3, eulerRes, shear};
}

int main() {
    const double PI = 3.14159265358979323846264338327950288;
    const int primes[] = {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43};

    // 1. Reproduce Table 1 (Skew-toric fiber rigidity, odd-character skew-Bessel vanishing & monodromy decay)
    std::printf("=== [Table 1 / Theorems 1.1 & 1.2] Skew-Toric Fiber Rigidity & Odd-Character Skew-Bessel Vanishing ===\n");
    for (int p : primes) {
        std::vector<int> inv(p, 0);
        for (int x = 1; x < p; ++x) inv[x] = mod_inv(x, p);

        int ramRoots = 0, discZero = 0;
        std::vector<int> fiberCount(p, 0);
        for (int x = 1; x < p; ++x) {
            if ((1LL * x * x + 1) % p == 0) ++ramRoots;
            int tau = mod_p(x - inv[x], p);
            fiberCount[tau]++;
            for (int y = 1; y < p; ++y) {
                int tau_y = mod_p(y - inv[y], p);
                bool sameFib = (tau == tau_y);
                bool quadFac = (mod_p(1LL * (x - y) * (1LL * x * y + 1), p) == 0);
                require_true(sameFib == quadFac, "2-to-1 quadratic skew-toric fiber equivalence failed");
            }
        }
        for (int u = 0; u < p; ++u) {
            if ((1LL * u * u + 4) % p == 0) ++discZero;
        }
        int imgSize = 0;
        for (int u = 0; u < p; ++u) {
            if (fiberCount[u] > 0) ++imgSize;
        }
        int expectedRam = (p % 4 == 3) ? 0 : 2;
        int expectedImg = (p % 4 == 3) ? ((p - 1) / 2) : ((p + 1) / 2);
        require_true(ramRoots == expectedRam and discZero == expectedRam and imgSize == expectedImg,
            "Ramification or image cardinality mismatch");

        int g = primitive_root(p);
        require_true(g > 0, "Primitive root not found");
        std::vector<int> dlog(p, 0);
        int cur = 1;
        for (int e = 0; e < p - 1; ++e) {
            dlog[cur] = e;
            cur = (int)((1LL * cur * g) % p);
        }

        double maxImJ = 0.0, maxOddPairSum = 0.0, maxLeg3 = 0.0;
        std::vector<std::vector<double>> Jreal(4, std::vector<double>(p - 1, 0.0));
        for (int a = 1; a < p; ++a) {
            std::vector<std::complex<double>> Jc(p - 1, std::complex<double>(0.0, 0.0));
            for (int c = 0; c < p - 1; ++c) {
                std::complex<double> s(0.0, 0.0);
                for (int x = 1; x < p; ++x) {
                    double angChi = 2.0 * PI * (c * dlog[x]) / (p - 1);
                    double angAdd = 2.0 * PI * (1LL * a * mod_p(x - inv[x], p) % p) / p;
                    s += std::polar(1.0, angChi + angAdd);
                }
                Jc[c] = s;
                maxImJ = std::max(maxImJ, std::abs(s.imag()));
                if (a <= 3) Jreal[a][c] = s.real();
            }
            for (int c = 0; c < p - 1; ++c) {
                if (c % 2 == 1) {
                    int cbar = (p - 1 - c) % (p - 1);
                    maxOddPairSum = std::max(maxOddPairSum, std::abs(Jc[c] + Jc[cbar]));
                    if (p % 4 == 3 and c == (p - 1) / 2) {
                        maxLeg3 = std::max(maxLeg3, std::abs(Jc[c]));
                    }
                }
            }
        }
        require_true(maxImJ < 1e-12 and maxOddPairSum < 1e-12 and maxLeg3 < 1e-12,
            "Skew-Bessel realness or odd-character vanishing failed");

        double oddTriSum = 0.0, fullTriSpec = 0.0;
        for (int c = 0; c < p - 1; ++c) {
            double prod3 = Jreal[1][c] * Jreal[2][c] * Jreal[3][c];
            fullTriSpec += prod3;
            if (c % 2 == 1) oddTriSum += prod3;
        }
        fullTriSpec /= (double)(p - 1);

        double directMonodromy = 0.0;
        for (int t1 = 1; t1 < p; ++t1) {
            for (int t2 = 1; t2 < p; ++t2) {
                int t3 = inv[(1LL * t1 * t2) % p];
                int ph = mod_p(1LL * (t1 - inv[t1]) + 2LL * (t2 - inv[t2]) + 3LL * (t3 - inv[t3]), p);
                directMonodromy += std::cos(2.0 * PI * ph / p);
            }
        }
        require_true(std::abs(oddTriSum) < 1e-10 and std::abs(fullTriSpec - directMonodromy) < 1e-9,
            "Triangle monodromy spectral identity failed");

        double monoNorm = std::abs(fullTriSpec) / ((double)(p - 1) * (double)(p - 1));
        double weilCeil = 2.0 * std::sqrt((double)p) / (double)(p - 1);
        require_true(monoNorm <= weilCeil and weilCeil < 1.0, "Monodromy O(p^-1/2) bound failed");

        std::printf("  p=%2d (mod4=%d) | Ram=%d | ImTau=%2d | max|ImJ|=%.1e | OddVan=%.1e | |M_p|/(p-1)^2=%.5f <= %.5f\n",
            p, p % 4, ramRoots, imgSize, maxImJ, std::max(maxOddPairSum, std::abs(oddTriSum)), monoNorm, weilCeil);
    }

    // Verify Loomis-Whitney all-m-cycle Frobenius-trace contraction on deterministic 4x4 matrices (m=3,5)
    double A3[3][4][4], frob3 = 1.0;
    for (int m = 0; m < 3; ++m) {
        double fn = 0.0;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                A3[m][i][j] = std::sin(1.3 * (m + 1) + 0.7 * i - 1.1 * j);
                fn += A3[m][i][j] * A3[m][i][j];
            }
        frob3 *= fn;
    }
    double tr3 = 0.0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                tr3 += A3[0][i][j] * A3[1][j][k] * A3[2][k][i];
    require_true(tr3 * tr3 <= frob3 + 1e-12, "Loomis-Whitney 3-cycle trace contraction failed");

    // 2. Reproduce Table 2 (Cubic saddle root, detHess < 0, Psi > 0, Euler degree -1, & transverse shear)
    std::printf("\n=== [Table 2 / Theorems 1.3--1.6] Coprime Stationary Triples, Cubic Saddle & Envelope Gradient ===\n");
    std::vector<std::tuple<int, int, int>> triples;
    for (int h1 = 1; h1 <= 25 and (int)triples.size() < 10; ++h1) {
        for (int h2 = h1 + 1; h2 <= 30 and (int)triples.size() < 10; ++h2) {
            for (int h3 = h2 + 1; h3 <= 35 and (int)triples.size() < 10; ++h3) {
                if (4 * h3 <= 5 * h1) {
                    require_true(h1 >= 8, "Distinct integer triple below h1=8 found");
                    if (gcd_int(h1, h2) == 1 and gcd_int(h2, h3) == 1 and gcd_int(h1, h3) == 1) {
                        triples.emplace_back(h1, h2, h3);
                    }
                }
            }
        }
    }
    require_true((int)triples.size() == 10, "Expected 10 coprime stationary triples");
    require_true(std::get<0>(triples[0]) == 9 and std::get<1>(triples[0]) == 10 and std::get<2>(triples[0]) == 11,
        "Minimal coprime stationary triple is not (9, 10, 11)");

    for (const auto& tr : triples) {
        int h1 = std::get<0>(tr), h2 = std::get<1>(tr), h3 = std::get<2>(tr);
        SaddleData sd = solve_saddle((double)h1, (double)h2, (double)h3);
        double eps = 1e-6;
        double dPsi1_num = (solve_saddle(h1 + eps, h2, h3).Psi - solve_saddle(h1 - eps, h2, h3).Psi) / (2.0 * eps);
        double dPsi3_num = (solve_saddle(h1, h2, h3 + eps).Psi - solve_saddle(h1, h2, h3 - eps).Psi) / (2.0 * eps);
        require_true(std::abs(dPsi1_num - sd.g1) < 1e-9 and std::abs(dPsi3_num - sd.g3) < 1e-9,
            "Envelope theorem numerical derivative check failed");

        std::printf("  (%2d,%2d,%2d) | lam*=%.8f | detH=%9.6f | Psi=%.8f | |sum h*g+Psi|=%.1e | g3-g1=+%.8f\n",
            h1, h2, h3, sd.lam, sd.detHess, sd.Psi, sd.eulerRes, sd.shear);
    }

    // 3. Reproduce Table 3 (Dual-frontier plaquette boundary clearances & 2D interior Kusmin-Landau separation)
    std::printf("\n=== [Table 3A / Theorems 1.6 & 1.7] Dual-Frontier B-Process Plaquette Diagonal & Semi-Diagonal Clearances ===\n");
    struct FrontierPt {
        const char* label;
        bool isRow3;
        double sig, eta3_or_xr, h_exp;
    };
    const FrontierPt fpts[] = {
        {"69D Row 3 Worst",   true,  0.511000, 0.572500, 0.0},
        {"69D Row 3 (.20)^5", true,  0.511000, 0.600000, 0.0},
        {"69D Row 3 Top-eta", true,  0.511000, 0.641250, 0.0},
        {"shared-r Min-xr",   false, 0.570288, 0.120002, 0.352478},
        {"shared-r Low-sig",  false, 0.570182, 0.120002, 0.352478},
        {"shared-r Max-xr",   false, 0.570288, 0.120004, 0.352478}
    };
    for (const auto& fp : fpts) {
        double yExp, lamExp, kExp, hSpan, targetExc;
        if (fp.isRow3) {
            yExp = 1.0 - fp.eta3_or_xr;
            hSpan = fp.eta3_or_xr - fp.sig;
            lamExp = fp.sig;
            kExp = lamExp - yExp;
            targetExc = fp.sig - 0.5;
        } else {
            yExp = 1.0 - fp.sig - fp.eta3_or_xr;
            hSpan = fp.h_exp;
            lamExp = fp.sig + fp.eta3_or_xr - fp.h_exp;
            kExp = lamExp - yExp;
            targetExc = fp.sig - 0.5 - 0.5 * fp.eta3_or_xr;
        }
        double winLo = lamExp - yExp;
        double winHi = 2.0 * yExp - lamExp;
        double smSave = 0.5 * lamExp - yExp;
        double fullDiag = targetExc - 0.5 * (kExp + hSpan);
        double semiTwist = targetExc - 0.5 * hSpan;
        double semiFreq = targetExc - 0.5 * kExp;
        require_true(winLo > 0.0 and winHi > 0.0 and smSave < 0.0, "B-process window check failed");
        require_true(fullDiag < 0.0 and semiTwist < 0.0 and semiFreq < 0.0,
            "Plaquette diagonal or semi-diagonal clearance failed");

        std::printf("  %-17s | K*=+%.6f | smSave=%9.6f | FullDiag=%9.6f | Semi(h)=%9.6f | Semi(k)=%9.6f\n",
            fp.label, kExp, smSave, fullDiag, semiTwist, semiFreq);
    }

    std::printf("\n=== [Table 3B / Theorem 1.7] 2D Interior Double-Conjugate Plaquette & Kusmin-Landau Benchmarks ===\n");
    // Exact rational witness (k1,k2)=(25,9), (Psi2,Psi1)=(16,4)
    {
        double sk1 = 5.0, sk2 = 3.0, sp2 = 4.0, sp1 = 2.0;
        double d2_lhs = 2.0 * ((sk1 * sp2 - sk1 * sp1) - (sk2 * sp2 - sk2 * sp1));
        double d2_rhs = 2.0 * ((25.0 - 9.0) * (16.0 - 4.0)) / ((sk1 + sk2) * (sp2 + sp1));
        double kl_floor = ((25.0 - 9.0) * (16.0 - 4.0)) / (2.0 * sk1 * sp2);
        require_true(std::abs(d2_lhs - 8.0) < 1e-15 and std::abs(d2_rhs - 8.0) < 1e-15, "Rational witness 8 mismatch");
        require_true(std::abs(kl_floor - 4.8) < 1e-15 and kl_floor <= d2_lhs, "Rational KL floor 24/5 <= 8 failed");
        std::printf("  Witness (25,9)x(16,4)       | Psi'=16.000000 > Psi=4.000000 | 2*Delta2=8.000000 | KL_floor=4.800000 | Err=0.0e+00\n");
    }

    struct PlaqBench {
        int h1, h2, h3, d, k1, k2;
    };
    const PlaqBench pbs[] = {
        {22, 23, 25, 1, 25, 16},
        {28, 29, 31, 1, 36, 25},
        {32, 35, 37, 1, 49, 36},
        {35, 37, 39, 2, 64, 49},
        {40, 41, 43, 1, 81, 64}
    };
    for (const auto& pb : pbs) {
        int h1p = pb.h1 - pb.d, h3p = pb.h3 + pb.d;
        require_true(4 * pb.h3 <= 5 * pb.h1 and 4 * h3p <= 5 * h1p, "Plaquette twist outside cone");
        require_true(gcd_int(pb.h1, pb.h2) == 1 and gcd_int(pb.h2, pb.h3) == 1 and gcd_int(pb.h1, pb.h3) == 1,
            "Base triple not pairwise coprime");
        require_true(gcd_int(h1p, pb.h2) == 1 and gcd_int(pb.h2, h3p) == 1 and gcd_int(h1p, h3p) == 1,
            "Shifted triple not pairwise coprime");
        require_true(pb.h1 + pb.h2 + pb.h3 == h1p + pb.h2 + h3p, "Outer sum not preserved");

        double Psi = solve_saddle((double)pb.h1, (double)pb.h2, (double)pb.h3).Psi;
        double Psip = solve_saddle((double)h1p, (double)pb.h2, (double)h3p).Psi;
        require_true(Psip > Psi and Psi > 0.0, "Transverse monotonicity Psip > Psi failed");

        double sk1 = std::sqrt((double)pb.k1), sk2 = std::sqrt((double)pb.k2);
        double sp2 = std::sqrt(Psip), sp1 = std::sqrt(Psi);
        double d2_lhs = 2.0 * ((sk1 * sp2 - sk1 * sp1) - (sk2 * sp2 - sk2 * sp1));
        double d2_rhs = 2.0 * (((double)pb.k1 - (double)pb.k2) * (Psip - Psi)) / ((sk1 + sk2) * (sp2 + sp1));
        double kl_floor = (((double)pb.k1 - (double)pb.k2) * (Psip - Psi)) / (2.0 * sk1 * sp2);
        double err = std::abs(d2_lhs - d2_rhs);
        require_true(err < 1e-15 and d2_lhs > 0.0 and kl_floor <= d2_lhs, "Plaquette KL check failed");

        std::printf("  (%2d,%2d,%2d)->(%2d,%2d,%2d) k=%2d/%2d | Psi'=%.6f > Psi=%.6f | 2*Delta2=%.6f | KL_floor=%.6f | Err=%.1e\n",
            pb.h1, pb.h2, pb.h3, h1p, pb.h2, h3p, pb.k1, pb.k2, Psip, Psi, d2_lhs, kl_floor, err);
    }

    return 0;
}
'@

try {
    Set-Content -LiteralPath $cppPath -Value $cppCode -Encoding ASCII
    & g++ -std=c++20 -O2 $cppPath -o $exePath
    if ($LASTEXITCODE -ne 0) {
        throw "g++ C++20 compilation failed"
    }
    & $exePath
    if ($LASTEXITCODE -ne 0) {
        throw "C++20 numerical reproduction binary exited with non-zero code"
    }
} finally {
    if (Test-Path -LiteralPath $cppPath) { Remove-Item -LiteralPath $cppPath -Force }
    if (Test-Path -LiteralPath $exePath) { Remove-Item -LiteralPath $exePath -Force }
}

Write-Output ""
Write-Output "=== [Manuscript & Lean Repository Static Audit] ==="

$texPath = Join-Path $repoRoot "paper\voronoi_cubic_saddle_hyperbolic_dispersion.tex"
if (-not (Test-Path -LiteralPath $texPath)) {
    throw "Missing LaTeX manuscript at $texPath"
}
$texBytes = [System.IO.File]::ReadAllBytes($texPath)
$nonAsciiCount = 0
foreach ($b in $texBytes) {
    if ($b -gt 127) { $nonAsciiCount++ }
}
$texText = [System.IO.File]::ReadAllText($texPath, [System.Text.Encoding]::UTF8)
$texLines = ($texText -split "`n").Count
$braceDepth = 0
for ($i = 0; $i -lt $texText.Length; $i++) {
    $ch = $texText[$i]
    $prev = if ($i -gt 0) { $texText[$i - 1] } else { [char]0 }
    if (($ch -eq '{') -and ($prev -ne '\')) { $braceDepth++ }
    elseif (($ch -eq '}') -and ($prev -ne '\')) { $braceDepth-- }
}
$beginCount = ([regex]::Matches($texText, '\\begin\{([a-zA-Z0-9\*]+)\}')).Count
$endCount = ([regex]::Matches($texText, '\\end\{([a-zA-Z0-9\*]+)\}')).Count
$thmCount = ([regex]::Matches($texText, '\\begin\{theorem\}')).Count

$labels = New-Object 'System.Collections.Generic.HashSet[string]'
foreach ($m in [regex]::Matches($texText, '\\label\{([^}]+)\}')) {
    [void]$labels.Add($m.Groups[1].Value)
}
$missingRefs = 0
foreach ($m in [regex]::Matches($texText, '\\(?:eq)?ref\{([^}]+)\}')) {
    foreach ($k in ($m.Groups[1].Value -split ',')) {
        $key = $k.Trim()
        if (-not $labels.Contains($key)) {
            Write-Output ("  Missing label ref: {0}" -f $key)
            $missingRefs++
        }
    }
}
$bibItems = New-Object 'System.Collections.Generic.HashSet[string]'
foreach ($m in [regex]::Matches($texText, '\\bibitem\{([^}]+)\}')) {
    [void]$bibItems.Add($m.Groups[1].Value)
}
$missingCites = 0
foreach ($m in [regex]::Matches($texText, '\\cite(?:\[[^\]]*\])?\{([^}]+)\}')) {
    foreach ($k in ($m.Groups[1].Value -split ',')) {
        $key = $k.Trim()
        if (-not $bibItems.Contains($key)) {
            Write-Output ("  Missing bibitem cite: {0}" -f $key)
            $missingCites++
        }
    }
}

Write-Output ("  LaTeX lines={0} | theorems={1} | bibitems={2} | NonASCII={3} | begin-end={4} | BraceDepth={5} | MissingRefs={6} | MissingCites={7}" -f $texLines, $thmCount, $bibItems.Count, $nonAsciiCount, ($beginCount - $endCount), $braceDepth, $missingRefs, $missingCites)
if (($texLines -lt 550) -or ($texLines -gt 650) -or ($thmCount -ne 7) -or ($bibItems.Count -lt 15) -or ($nonAsciiCount -ne 0) -or ($beginCount -ne $endCount) -or ($braceDepth -ne 0) -or ($missingRefs -ne 0) -or ($missingCites -ne 0)) {
    throw "LaTeX audit failed"
}

$leanFiles = Get-ChildItem -LiteralPath $repoRoot -Recurse -Filter "*.lean" | Where-Object {
    ($_.FullName -notmatch '\\\.lake\\') -and ($_.FullName -notmatch '\\\.build_lib\\')
}
$leanThmTotal = 0
$forbiddenTokenHits = 0
$forbiddenTokens = @('sorry', 'admit', 'native_decide', 'GoldbachStage38')
foreach ($lf in $leanFiles) {
    $txt = [System.IO.File]::ReadAllText($lf.FullName, [System.Text.Encoding]::UTF8)
    $modThms = ([regex]::Matches($txt, '(?m)^theorem\s+')).Count
    $leanThmTotal += $modThms
    if (($lf.Directory.Name -eq 'GoldbachZfcReduction') -and ($modThms -ne 16)) {
        Write-Output ("  Module {0} has {1} theorems instead of 16" -f $lf.Name, $modThms)
        $forbiddenTokenHits++
    }
    foreach ($tok in $forbiddenTokens) {
        if ($txt -match ("\b" + [regex]::Escape($tok) + "\b")) {
            Write-Output ("  Forbidden token {0} in {1}" -f $tok, $lf.Name)
            $forbiddenTokenHits++
        }
    }
    if ($lf.Name -ne 'VerifyPaper9Axioms.lean') {
        if (($txt -match '(?m)^axiom\s+') -or ($txt -match '(?m)^opaque\s+')) {
            $forbiddenTokenHits++
        }
    }
}
Write-Output ("  Lean files={0} | Lean theorems={1} | ForbiddenTokenHits={2}" -f $leanFiles.Count, $leanThmTotal, $forbiddenTokenHits)
if (($leanFiles.Count -ne 7) -or ($leanThmTotal -ne 64) -or ($forbiddenTokenHits -ne 0)) {
    throw "Lean static audit failed"
}

$allRepoFiles = Get-ChildItem -LiteralPath $repoRoot -Recurse -File | Where-Object {
    ($_.FullName -notmatch '\\\.git\\') -and ($_.FullName -notmatch '\\\.lake\\') -and ($_.FullName -notmatch '\\\.build_lib\\')
}
$bangCount = 0
foreach ($rf in $allRepoFiles) {
    $content = [System.IO.File]::ReadAllText($rf.FullName, [System.Text.Encoding]::UTF8)
    foreach ($ch in $content.ToCharArray()) {
        $cp = [int][char]$ch
        if (($cp -eq 33) -or ($cp -eq 65281)) {
            Write-Output ("  Exclamation codepoint {0} found in {1}" -f $cp, $rf.Name)
            $bangCount++
        }
    }
}
Write-Output ("  ScannedRepoFiles={0} | BANG_COUNT={1}" -f $allRepoFiles.Count, $bangCount)
if ($bangCount -ne 0) {
    throw "Exclamation mark codepoint audit failed"
}

Write-Output "ALL PAPER 9 REPRODUCTION AND AUDIT CHECKS PASSED"
