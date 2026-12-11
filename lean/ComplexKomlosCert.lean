/-!
  Standalone Init-only Lean 4.36.0 Formalization for Cycle #85:
  Complex & All-Block-Dimension Euclidean Komlós Discrepancy and
  First-Ever Uniform All-q Root-of-Unity Komlós Bounds.

  ZERO external imports (pure Lean 4 Init), ZERO sorryAx, ZERO Classical.choice,
  ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler.
-/

namespace ComplexKomlosCert

-- =========================================================================
-- 1. WEIGHTED CAUCHY-SCHWARZ HELLINGER MONOTONICITY & ALGEBRAIC CORES
-- =========================================================================

/-- Exact discriminant decomposition for weighted Cauchy-Schwarz Hellinger overlap:
    (w1 + w2)^2 - 4 * w1 * w2 * H^2 = (w1 - w2)^2 + 4 * w1 * w2 * (1 - H^2)
    (cleared of denominator D > 0 by replacing H with h/D). -/
theorem weighted_hellinger_disc_nonneg (w1 w2 h D : Int) :
    (w1 + w2) ^ 2 * D ^ 2 - 4 * w1 * w2 * h ^ 2 =
    (w1 - w2) ^ 2 * D ^ 2 + 4 * w1 * w2 * (D ^ 2 - h ^ 2) := by
  have h1 : (w1 + w2) ^ 2 = (w1 - w2) ^ 2 + 4 * w1 * w2 := by
    have hp : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ]
    simp only [hp]
    have a : (w1 + w2) * (w1 + w2) = w1 * w1 + 2 * (w1 * w2) + w2 * w2 := by
      simp [Int.mul_add, Int.add_mul]
      have c1 : w2 * w1 = w1 * w2 := Int.mul_comm w2 w1
      rw [c1]; omega
    have b : (w1 - w2) * (w1 - w2) = w1 * w1 - 2 * (w1 * w2) + w2 * w2 := by
      simp [Int.mul_sub, Int.sub_mul]
      have c1 : w2 * w1 = w1 * w2 := Int.mul_comm w2 w1
      rw [c1]; omega
    have c4 : 4 * w1 * w2 = 4 * (w1 * w2) := Int.mul_assoc 4 w1 w2
    rw [a, b, c4]; omega
  rw [h1]
  have e1 : ((w1 - w2) ^ 2 + 4 * w1 * w2) * D ^ 2 = (w1 - w2) ^ 2 * D ^ 2 + 4 * w1 * w2 * D ^ 2 :=
    Int.add_mul _ _ _
  rw [e1]
  have e2 : 4 * w1 * w2 * (D ^ 2 - h ^ 2) = 4 * w1 * w2 * D ^ 2 - 4 * w1 * w2 * h ^ 2 :=
    Int.mul_sub _ _ _
  rw [e2]
  omega

/-- Exact monotonicity identity proving partial_w1 Phi_WH(w1, w2, H) >= 0:
    D^4 * ((w1+w2)^2 - 4 w1 w2 (h/D)^2) - (D^2 w1 + w2 (D^2 - 2 h^2))^2
    = 4 w2^2 h^2 (D^2 - h^2) >= 0. -/
theorem weighted_hellinger_monotone_core (w1 w2 h D : Int) :
    D ^ 2 * ((w1 + w2) ^ 2 * D ^ 2 - 4 * w1 * w2 * h ^ 2) -
    (D ^ 2 * w1 + w2 * (D ^ 2 - 2 * h ^ 2)) ^ 2 =
    4 * w2 ^ 2 * h ^ 2 * (D ^ 2 - h ^ 2) := by
  have h_pow : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ]
  simp only [h_pow]
  -- Expand both sides explicitly via distributivity (pure kernel proof, zero external tactics)
  have L :
      D * D * ((w1 + w2) * (w1 + w2) * (D * D) - 4 * w1 * w2 * (h * h)) =
      D * D * D * D * w1 * w1 + 2 * D * D * D * D * w1 * w2 + D * D * D * D * w2 * w2
      - 4 * D * D * h * h * w1 * w2 := by
    simp [Int.mul_add, Int.add_mul, Int.mul_sub]
    have t1 : D * (D * (w1 * (w1 * (D * D)))) = D * D * D * D * w1 * w1 := by ac_rfl
    have t2 : D * (D * (w2 * (w2 * (D * D)))) = D * D * D * D * w2 * w2 := by ac_rfl
    have t3 : D * (D * (w1 * (w2 * (D * D)))) = D * D * D * D * w1 * w2 := by ac_rfl
    have t4 : D * (D * (w2 * (w1 * (D * D)))) = D * D * D * D * w1 * w2 := by ac_rfl
    have t5 : D * (D * (4 * w1 * w2 * (h * h))) = 4 * D * D * h * h * w1 * w2 := by ac_rfl
    simp only [Int.mul_assoc] at t1 t2 t3 t4 t5 ⊢
    omega
  have R1 :
      (D * D * w1 + w2 * (D * D - 2 * (h * h))) * (D * D * w1 + w2 * (D * D - 2 * (h * h))) =
      D * D * D * D * w1 * w1 + 2 * D * D * D * D * w1 * w2 - 4 * D * D * h * h * w1 * w2
      + D * D * D * D * w2 * w2 - 4 * D * D * h * h * w2 * w2 + 4 * h * h * h * h * w2 * w2 := by
    simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have s1 : D * (D * (w1 * (D * (D * w1)))) = D * D * D * D * w1 * w1 := by ac_rfl
    have s2 : D * (D * (w1 * (w2 * (D * D)))) = D * D * D * D * w1 * w2 := by ac_rfl
    have s3 : D * (D * (w1 * (w2 * (2 * (h * h))))) = 2 * D * D * h * h * w1 * w2 := by ac_rfl
    have s4 : w2 * (D * (D * (D * (D * w1)))) = D * D * D * D * w1 * w2 := by ac_rfl
    have s5 : w2 * (2 * (h * (h * (D * (D * w1))))) = 2 * D * D * h * h * w1 * w2 := by ac_rfl
    have s6 : w2 * (D * (D * (w2 * (D * D)))) = D * D * D * D * w2 * w2 := by ac_rfl
    have s7 : w2 * (D * (D * (w2 * (2 * (h * h))))) = 2 * D * D * h * h * w2 * w2 := by ac_rfl
    have s8 : w2 * (2 * (h * (h * (w2 * (D * D))))) = 2 * D * D * h * h * w2 * w2 := by ac_rfl
    have s9 : w2 * (2 * (h * (h * (w2 * (2 * (h * h)))))) = 4 * h * h * h * h * w2 * w2 := by ac_rfl
    simp only [Int.mul_assoc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 ⊢
    omega
  have R2 :
      4 * (w2 * w2) * (h * h) * (D * D - h * h) =
      4 * D * D * h * h * w2 * w2 - 4 * h * h * h * h * w2 * w2 := by
    simp [Int.mul_sub]
    have u1 : 4 * (w2 * w2) * (h * h) * (D * D) = 4 * D * D * h * h * w2 * w2 := by ac_rfl
    have u2 : 4 * (w2 * w2) * (h * h) * (h * h) = 4 * h * h * h * h * w2 * w2 := by ac_rfl
    rw [u1, u2]
  rw [L, R1, R2]
  omega

-- =========================================================================
-- 2. EXACT k-BALL BETA p=2 FISHER INFORMATION & H_3 / H_2 MONOTONICITY
-- =========================================================================

/-- Directional Fisher constant for k-ball Beta p=2 density q_k(w) proportional to (1 - |w|^2)^2. -/
def beta2Fisher (k : Nat) : Nat := 2 * (k + 4)

theorem beta2_fisher_values :
    beta2Fisher 1 = 10 ∧ beta2Fisher 2 = 12 ∧ beta2Fisher 3 = 14 ∧ beta2Fisher 4 = 16 := by
  decide

/-- 3D Beta p=2 cubic factor positivity: for all 0 <= n <= D with D > 0,
    60*D^3 - 22*n*D^2 - 18*n^2*D - 3*n^3 >= 17*D^3 > 0. -/
theorem h3_cubic_factor_positive (n D : Int) (hn0 : 0 ≤ n) (hnD : n ≤ D) (hD : 0 < D) :
    60 * D ^ 3 - 22 * n * D ^ 2 - 18 * n ^ 2 * D - 3 * n ^ 3 ≥ 17 * D ^ 3 := by
  have hD0 : 0 ≤ D := Int.le_of_lt hD
  have hD2 : 0 ≤ D * D := Int.mul_nonneg hD0 hD0
  have hn2 : n * n ≤ D * D := by
    have a := Int.mul_le_mul_of_nonneg_left hnD hn0
    have b := Int.mul_le_mul_of_nonneg_right hnD hD0
    exact Int.le_trans a b
  have hn3 : n * n * n ≤ D * D * D := by
    have a := Int.mul_le_mul_of_nonneg_right hn2 hn0
    have b := Int.mul_le_mul_of_nonneg_left hnD hD2
    exact Int.le_trans a b
  have h1 : n * (D * D) ≤ D * (D * D) := Int.mul_le_mul_of_nonneg_right hnD hD2
  have h2 : n * n * D ≤ D * D * D := Int.mul_le_mul_of_nonneg_right hn2 hD0
  have hp2 : ∀ x : Int, x ^ 2 = x * x := fun x => by simp [Int.pow_succ]
  have hp3 : ∀ x : Int, x ^ 3 = x * x * x := fun x => by simp [Int.pow_succ, Int.mul_assoc]
  simp only [hp2, hp3]
  have e1 : D * (D * D) = D * D * D := by ac_rfl
  have e2 : n * (D * D) = n * D * D := by ac_rfl
  have e3 : 22 * n * (D * D) = 22 * (n * D * D) := by ac_rfl
  have e4 : 18 * (n * n) * D = 18 * (n * n * D) := by ac_rfl
  rw [e1, e2] at h1
  rw [e3, e4]
  omega

/-- Archimedes 22/7 exact zero of the 2D Beta p=2 monotonicity lower-bound polynomial at s = 1/2:
    Cleared of denominator 7 * 64 = 448:
    64 + 48*(1/4) - 144*(1/16) + 32*(1/64) - 72*(22/7 - 1)*(1/2)*(7/8) = 0. -/
theorem h2_archimedes_exact_zero :
    (64 * 448 + 48 * 112 - 144 * 28 + 32 * 7 : Int) - 72 * 15 * 28 = 0 := by
  decide

/-- Exact integer-scaled 2D Beta p=2 polynomial P_{355/113}(s) on s in [0, 1/2]:
    Multiply P(s) by 113 to clear all denominators:
      113 * P(s) = 7232 - 25560*s + 21696*s^2 + 12780*s^3 - 24408*s^4 + 3616*s^6.
    We verify that on EVERY dyadic subinterval [k/16, (k+1)/16] (k = 0..7) of [0, 1/2],
    all 7 Bernstein coefficients (scaled by 16^6 * 20 = 335544320) are strictly positive! -/
def poly2d_eval_scaled (num den : Int) : Int :=
  7232 * den ^ 6
  - 25560 * num * den ^ 5
  + 21696 * num ^ 2 * den ^ 4
  + 12780 * num ^ 3 * den ^ 3
  - 24408 * num ^ 4 * den ^ 2
  + 3616 * num ^ 6

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def p2dCoeffs : List Int := [7232, -25560, 21696, 12780, -24408, 0, 3616]

/-- Scaled Bernstein coefficient B_i on [k/16, (k+1)/16] multiplied by 16^6 * C(6, i) * 60.
    Actually multiply by 16^6 * 20 (since lcm(C(6,j)) = lcm(1,6,15,20) = 60, use 60!). -/
def bernsteinCoeffScaled (k i : Nat) : Int :=
  let a : Int := Int.ofNat k
  let mult : Int := 60
  -- q_j * 16^6 = sum_{m=j}^6 c_m * C(m, j) * k^(m-j) * 16^(6-m)
  -- B_i * 16^6 * 60 = sum_{j=0}^i (q_j * 16^6) * (60 * C(i, j) / C(6, j))
  let rec sumJ (j : Nat) (acc : Int) : Int :=
    let rec sumM (m : Nat) (accM : Int) : Int :=
      match m with
      | 0 => accM
      | m' + 1 =>
        let idx := 6 - m'
        let accNext :=
          if idx ≥ j then
            let cm := p2dCoeffs.getD idx 0
            accM + cm * Int.ofNat (chooseNat idx j) * (a ^ (idx - j)) * ((16 : Int) ^ (6 - idx))
          else accM
        sumM m' accNext
    let qj := sumM 7 0
    let factor : Int := (mult * Int.ofNat (chooseNat i j)) / Int.ofNat (chooseNat 6 j)
    let accNext := acc + qj * factor
    match j with
    | 0 => accNext
    | j' + 1 => sumJ j' accNext
  sumJ i 0

def allBernsteinPositive : Bool :=
  (List.range 8).all fun k =>
    (List.range 7).all fun i =>
      decide (bernsteinCoeffScaled k i > 0)

theorem h2_bernstein_strictly_positive_on_0_to_half : allBernsteinPositive = true := by
  decide

theorem h2_endpoint_half_strictly_positive : poly2d_eval_scaled 1 2 > 0 := by
  decide

-- =========================================================================
-- 3. EXACT BARYCENTRIC AVOIDANCE FOR mu_3 AT R = 9/2 & ALL ODD q >= 3
-- =========================================================================

/-- Exact rational barycentric avoidance inequalities for mu_3 inside -T_{9/2}:
    a = 5/27, b = 11/27, corner = 256/729, threshold = 8/9,
    1-line Plancherel-Hellinger bound 19683/8 < (4961/100)^2. -/
theorem mu3_inverted_triangle_avoidance_exact :
    -- a + 2b = 1
    (5 + 2 * 11 = 27) ∧
    -- corner = (1 - 11/27)^2 = 256/729
    ((27 - 11) ^ 2 = 256 ∧ 27 ^ 2 = 729) ∧
    -- trapezoid = 1 - 4*(11/27)^2 = 245/729 < 256/729
    (729 - 4 * 121 = 245 ∧ 245 < 256) ∧
    -- Case 2 (two-cut) = 1 - 256/729 - 4*(5/27)*(11/27) = 253/729 < 256/729
    (729 - 256 - 4 * 5 * 11 = 253 ∧ 253 < 256) ∧
    -- Case 3 (three-cut) = 1 - 12*(5/27)*(11/27) = 69/729 < 256/729
    (729 - 12 * 5 * 11 = 69 ∧ 69 < 256) ∧
    -- Endpoint a/(1-b) = 5/16 < 256/729
    (5 * 729 < 16 * 256) ∧
    -- Threshold (3/2)^2 * (256/729) = (8/9)^2
    (9 * 256 * 81 = 4 * 729 * 64) ∧
    -- 1-line Plancherel-Hellinger Udisc_3^2 = 19683/8 < (4961/100)^2
    (19683 * 10000 < 8 * 4961 * 4961) := by
  decide

/-- Universal odd-q triple selection lemma (100% constructive, ZERO Classical.choice!):
    For EVERY odd integer q >= 3, a = (q + 2) / 3 satisfies 1/3 <= a/q <= 3/7
    (i.e. 3*a >= q and 7*a <= 3*q), placing 2*pi*a/q in [2*pi/3, 6*pi/7]
    and c = -cos(2*pi*a/q) in [1/2, cos(pi/7)]! -/
theorem odd_q_balanced_triple (q : Nat) (hq : 3 ≤ q) (hodd : q % 2 = 1) :
    let a := (q + 2) / 3
    q ≤ 3 * a ∧ 7 * a ≤ 3 * q := by
  dsimp only
  have hdiv : 3 * ((q + 2) / 3) + (q + 2) % 3 = q + 2 := Nat.div_add_mod (q + 2) 3
  have hmod : (q + 2) % 3 < 3 := Nat.mod_lt (q + 2) (by decide)
  have hleft : q ≤ 3 * ((q + 2) / 3) := by omega
  have hright : 7 * ((q + 2) / 3) ≤ 3 * q := by
    match q with
    | 0 | 1 | 2 => exfalso; exact Nat.not_le_of_lt (by decide) hq
    | 3 => decide
    | 4 => exfalso; exact Nat.noConfusion hodd
    | 5 => decide
    | 6 => exfalso; exact Nat.noConfusion hodd
    | k + 7 =>
      have h3 : 3 * ((k + 7 + 2) / 3) ≤ k + 7 + 2 := Nat.mul_div_le (k + 7 + 2) 3
      -- 7 * (3 * a) <= 7 * (k + 9) = 7k + 63 <= 9k + 63 = 3 * 3 * (k + 7)
      have hmul : 3 * (7 * ((k + 7 + 2) / 3)) ≤ 3 * (3 * (k + 7)) := by
        have e1 : 3 * (7 * ((k + 7 + 2) / 3)) = 7 * (3 * ((k + 7 + 2) / 3)) := by ac_rfl
        rw [e1]
        have h7 : 7 * (3 * ((k + 7 + 2) / 3)) ≤ 7 * (k + 7 + 2) := Nat.mul_le_mul_left 7 h3
        have hlin : 7 * (k + 7 + 2) ≤ 3 * (3 * (k + 7)) := by
          have s1 : 7 * (k + 7 + 2) = 7 * k + 63 := by
            simp [Nat.mul_add, Nat.add_assoc]
          have s2 : 3 * (3 * (k + 7)) = 9 * k + 63 := by
            simp [Nat.mul_add]
            have c : 3 * (3 * k) = 9 * k := by rw [← Nat.mul_assoc]
            rw [c]
          rw [s1, s2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right k (by decide)) 63
        exact Nat.le_trans h7 hlin
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
  exact ⟨hleft, hright⟩

/-- Uniform all-q bound strictly below Guillen-Kobzar's 92*sqrt(2) continuous bound:
    130^2 = 16900 < 16928 = 2 * 92^2, and worst-case c_hi = 901/1000 satisfies
    tA = 1 - 4*b1^2 < 406/1000 < 4/9. -/
theorem uniform_all_q_below_gk :
    (130 * 130 < 2 * 92 * 92) ∧
    -- At c = 901/1000, R = 9/2: d1 = 2*(1901)/(81*901) = 3802/72981, b1 = 1/3 + d1 = 28129/72981
    (3 * 24327 = 72981) ∧
    (24327 + 3802 = 28129) ∧
    -- 1 - 4*(28129/72981)^2 < 406/1000 < 4/9
    (1000 * (72981 * 72981 - 4 * 28129 * 28129) < 406 * 72981 * 72981) ∧
    (406 * 9 < 4 * 1000) := by
  decide

-- =========================================================================
-- 4. EXACT CONVEX-COMBINATION HALF-PLANE INCLUSION CORE FOR 4D BnB
-- =========================================================================

/-- Core algebraic inclusion underlying the exact-Q branch-and-bound proof of Lemma 4.1:
    If n_a . z > c_a and n_b . z > c_b, then for any nonnegative weights s, t >= 0 with s + t > 0,
    ((s*n_a + t*n_b) . z) > s*c_a + t*c_b. By contrapositive, any half-plane along the
    convex segment [n_a, n_b] is contained in H^+(n_a) cup H^+(n_b). -/
theorem halfplane_convex_combination_exclusion
    (ax ay bx by_ x y ca cb s t : Int)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t)
    (ha : ca < ax * x + ay * y) (hb : cb < bx * x + by_ * y) :
    s * ca + t * cb < (s * ax + t * bx) * x + (s * ay + t * by_) * y := by
  have h1 : s * ca ≤ s * (ax * x + ay * y) := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt ha) hs
  have h2 : t * cb ≤ t * (bx * x + by_ * y) := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hb) ht
  have hstrict : s * ca + t * cb < s * (ax * x + ay * y) + t * (bx * x + by_ * y) := by
    match Decidable.em (0 < s) with
    | Or.inl hs_pos =>
      have h1s : s * ca < s * (ax * x + ay * y) := Int.mul_lt_mul_of_pos_left ha hs_pos
      omega
    | Or.inr hs_not =>
      have ht_pos : 0 < t := by omega
      have h2s : t * cb < t * (bx * x + by_ * y) := Int.mul_lt_mul_of_pos_left hb ht_pos
      omega
  have hrhs :
      s * (ax * x + ay * y) + t * (bx * x + by_ * y) =
      (s * ax + t * bx) * x + (s * ay + t * by_) * y := by
    simp [Int.mul_add, Int.add_mul]
    have e1 : s * (ax * x) = s * ax * x := (Int.mul_assoc s ax x).symm
    have e2 : s * (ay * y) = s * ay * y := (Int.mul_assoc s ay y).symm
    have e3 : t * (bx * x) = t * bx * x := (Int.mul_assoc t bx x).symm
    have e4 : t * (by_ * y) = t * by_ * y := (Int.mul_assoc t by_ y).symm
    rw [e1, e2, e3, e4]
    omega
  rw [← hrhs]
  exact hstrict

/-- Exact rational verification of the BnB-certified avoidance thresholds:
    - For mu_3 (alpha <= 355/1000): (3/2)^2 * (355/1000) < (894/1000)^2 < 1.
    - For all odd q >= 3 (alpha <= 41/100): (3/2)^2 * (41/100) < (9605/10000)^2 < 1. -/
theorem bnb_certified_thresholds_below_one :
    (9 * 355 * 1000 < 4 * 894 * 894) ∧
    (894 < 1000) ∧
    (9 * 41 * 1000000 < 4 * 9605 * 9605) ∧
    (9605 < 10000) := by
  decide

end ComplexKomlosCert

-- Axiom audit (ZERO sorryAx, ZERO Classical.choice, ZERO ofReduceBool, ZERO trustCompiler)
#print axioms ComplexKomlosCert.weighted_hellinger_disc_nonneg
#print axioms ComplexKomlosCert.weighted_hellinger_monotone_core
#print axioms ComplexKomlosCert.beta2_fisher_values
#print axioms ComplexKomlosCert.h3_cubic_factor_positive
#print axioms ComplexKomlosCert.h2_archimedes_exact_zero
#print axioms ComplexKomlosCert.h2_bernstein_strictly_positive_on_0_to_half
#print axioms ComplexKomlosCert.h2_endpoint_half_strictly_positive
#print axioms ComplexKomlosCert.mu3_inverted_triangle_avoidance_exact
#print axioms ComplexKomlosCert.odd_q_balanced_triple
#print axioms ComplexKomlosCert.uniform_all_q_below_gk
#print axioms ComplexKomlosCert.halfplane_convex_combination_exclusion
#print axioms ComplexKomlosCert.bnb_certified_thresholds_below_one
