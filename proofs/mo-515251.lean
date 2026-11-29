import OMAStatements.S_mo_515251
import Mathlib



/-! Milestone 1 for mo-515251: the floor-sum inequality follows from
`∑_{x=1}^{p-1} x * (x / p) < 0`. -/

namespace M515251

open Finset

/-- The floor sum `F(p)` of the statement. -/
def F (p : ℕ) : ℕ := ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), a ^ 2 / p

/-- Sum of squares: `6 * ∑_{a=1}^h a^2 = h (h+1) (2h+1)`. -/
lemma six_sum_sq (h : ℕ) : 6 * ∑ a ∈ Icc 1 h, a ^ 2 = h * (h + 1) * (2 * h + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    ring

/-- Splitting each square by division by `p`. -/
lemma sum_sq_split (p h : ℕ) :
    ∑ a ∈ Icc 1 h, a ^ 2 = p * ∑ a ∈ Icc 1 h, a ^ 2 / p + ∑ a ∈ Icc 1 h, a ^ 2 % p := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => (Nat.div_add_mod (a ^ 2) p).symm


variable (p : ℕ) [hp : Fact p.Prime]

/-- The quadratic residues in `[1, p)`. -/
def Q : Finset ℕ := (Ico 1 p).filter fun x => legendreSym p x = 1

/-- The non-residues in `[1, p)`. -/
def N : Finset ℕ := (Ico 1 p).filter fun x => legendreSym p x = -1

lemma legendre_pm_one {x : ℕ} (hx : x ∈ Ico 1 p) : legendreSym p x = 1 ∨ legendreSym p x = -1 := by
  apply legendreSym.eq_one_or_neg_one
  intro h
  have : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (by exact_mod_cast h)
  have hx' := mem_Ico.mp hx
  have : p ∣ x := by exact_mod_cast this
  have := Nat.le_of_dvd (by omega) this
  omega

/-- The squares of `1, …, (p-1)/2` modulo `p` are exactly the quadratic residues, each once. -/
lemma injOn_sq (hp2 : p ≠ 2) : Set.InjOn (fun a => a ^ 2 % p) (Icc 1 ((p - 1) / 2) : Set ℕ) := by
  intro a ha b hb hab
  simp only [coe_Icc, Set.mem_Icc] at ha hb
  have hpodd : p % 2 = 1 := (Nat.Prime.eq_one_or_self_of_dvd hp.out 2 |> fun _ => by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h)
  have hcast : ((a : ZMod p)) ^ 2 = ((b : ZMod p)) ^ 2 := by
    have := congrArg (fun x : ℕ => (x : ZMod p)) hab
    simpa [ZMod.natCast_mod] using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcast with h | h
  · have := (ZMod.natCast_eq_natCast_iff' a b p).mp h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · exfalso
    have h0 : ((a + b : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
    have := (ZMod.natCast_eq_zero_iff (a + b) p).mp h0
    have := Nat.le_of_dvd (by omega) this
    omega

lemma image_sq (hp2 : p ≠ 2) : (Icc 1 ((p - 1) / 2)).image (fun a => a ^ 2 % p) = Q p := by
  have hpodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  ext x
  simp only [mem_image, mem_Icc, Q, mem_filter, mem_Ico]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    have hna : (a : ZMod p) ≠ 0 := by
      intro h
      have := (ZMod.natCast_eq_zero_iff a p).mp h
      have := Nat.le_of_dvd (by omega) this
      omega
    have hpos : 0 < a ^ 2 % p := by
      rcases Nat.eq_zero_or_pos (a ^ 2 % p) with h | h
      · exfalso; apply hna
        have : p ∣ a ^ 2 := Nat.dvd_of_mod_eq_zero h
        have := (Nat.Prime.dvd_of_dvd_pow hp.out this)
        exact (ZMod.natCast_eq_zero_iff a p).mpr this
      · exact h
    refine ⟨⟨hpos, Nat.mod_lt _ hp.out.pos⟩, ?_⟩
    have hna' : (((a : ℤ)) : ZMod p) ≠ 0 := by exact_mod_cast hna
    have key : legendreSym p ((a : ℤ) ^ 2) = 1 := legendreSym.sq_one' p hna'
    rw [legendreSym.mod] at key ⊢
    convert key using 2
    push_cast
    exact Int.emod_emod_of_dvd _ (dvd_refl _)
  · rintro ⟨⟨hx1, hx2⟩, hx⟩
    have hx0 : ((x : ℤ) : ZMod p) ≠ 0 := by
      intro h
      have : (p : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h
      have : p ∣ x := by exact_mod_cast this
      have := Nat.le_of_dvd (by omega) this
      omega
    obtain ⟨c, hc⟩ := (legendreSym.eq_one_iff p hx0).mp hx
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hx0 (by exact_mod_cast hc)
    have hcv : c.val < p := ZMod.val_lt c
    have hcv0 : 0 < c.val := by
      rcases Nat.eq_zero_or_pos c.val with h | h
      · exact absurd ((ZMod.val_eq_zero c).mp h) hc0
      · exact h
    -- pick the representative of `± c` in `[1, (p-1)/2]`
    by_cases hsmall : c.val ≤ (p - 1) / 2
    · refine ⟨c.val, ⟨hcv0, hsmall⟩, ?_⟩
      have : ((c.val ^ 2 : ℕ) : ZMod p) = (x : ZMod p) := by
        push_cast; rw [ZMod.natCast_zmod_val, sq]; exact_mod_cast hc.symm
      have := (ZMod.natCast_eq_natCast_iff' _ _ p).mp this
      rwa [Nat.mod_eq_of_lt hx2] at this
    · refine ⟨p - c.val, ⟨by omega, by omega⟩, ?_⟩
      have : (((p - c.val) ^ 2 : ℕ) : ZMod p) = (x : ZMod p) := by
        rw [Nat.cast_pow, Nat.cast_sub hcv.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
        rw [zero_sub, neg_sq, sq]; exact_mod_cast hc.symm
      have := (ZMod.natCast_eq_natCast_iff' _ _ p).mp this
      rwa [Nat.mod_eq_of_lt hx2] at this

/-- The character sum `S = ∑_{x=1}^{p-1} x (x/p)`. -/
def S : ℤ := ∑ x ∈ Ico 1 p, (x : ℤ) * legendreSym p x

lemma S_eq : S p = ∑ x ∈ Q p, (x : ℤ) - ∑ x ∈ N p, (x : ℤ) := by
  unfold S Q N
  rw [← sum_filter_add_sum_filter_not (Ico 1 p) (fun x : ℕ => legendreSym p x = 1)]
  have h2 : (Ico 1 p).filter (fun x : ℕ => ¬ legendreSym p x = 1) =
      (Ico 1 p).filter (fun x : ℕ => legendreSym p x = -1) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hne⟩
      exact ⟨hx, (legendre_pm_one p hx).resolve_left hne⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, by rw [h]; decide⟩
  rw [h2, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, mul_one]
  · exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]; ring

lemma QN_total : ∑ x ∈ Q p, (x : ℤ) + ∑ x ∈ N p, (x : ℤ) = ∑ x ∈ Ico 1 p, (x : ℤ) := by
  unfold Q N
  rw [← sum_filter_add_sum_filter_not (Ico 1 p) (fun x : ℕ => legendreSym p x = 1)]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, by rw [h]; decide⟩
  · rintro ⟨hx, hne⟩
    exact ⟨hx, (legendre_pm_one p hx).resolve_left hne⟩

lemma two_sum_Ico (p : ℕ) : 2 * ∑ x ∈ Ico 1 p, (x : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [sum_Ico_succ_top (by omega), mul_add, ih]
      push_cast; ring

/-- Milestone 1: the inequality of mo-515251 follows from `S < 0`. -/
theorem of_S_neg (hp2 : p ≠ 2) (hS : S p < 0) :
    ((p : ℤ) - 1) * ((p : ℤ) - 5) < 24 * (F p : ℤ) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  set h := (p - 1) / 2 with hh
  have hp_eq : p = 2 * h + 1 := by omega
  have hR : ∑ a ∈ Icc 1 h, a ^ 2 % p = ∑ x ∈ Q p, x := by
    rw [← image_sq p hp2, sum_image (injOn_sq p hp2)]
  have hsplit := sum_sq_split p h
  have hsix := six_sum_sq h
  have hQN := QN_total p
  have htwo := two_sum_Ico p
  rw [S_eq] at hS
  have hRz : ((∑ a ∈ Icc 1 h, a ^ 2 % p : ℕ) : ℤ) = ∑ x ∈ Q p, (x : ℤ) := by
    rw [hR]; push_cast; rfl
  have hFz : (F p : ℤ) = ((∑ a ∈ Icc 1 h, a ^ 2 / p : ℕ) : ℤ) := rfl
  have hsplitz : ((∑ a ∈ Icc 1 h, a ^ 2 : ℕ) : ℤ) =
      (p : ℤ) * ((∑ a ∈ Icc 1 h, a ^ 2 / p : ℕ) : ℤ) + ((∑ a ∈ Icc 1 h, a ^ 2 % p : ℕ) : ℤ) := by
    exact_mod_cast hsplit
  have hsixz : 6 * ((∑ a ∈ Icc 1 h, a ^ 2 : ℕ) : ℤ) = (h : ℤ) * ((h : ℤ) + 1) * (2 * (h : ℤ) + 1) := by
    exact_mod_cast hsix
  have hpz : (p : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hp_eq
  rw [hFz]
  set A := ((∑ a ∈ Icc 1 h, a ^ 2 / p : ℕ) : ℤ)
  set R := ∑ x ∈ Q p, (x : ℤ)
  set Nn := ∑ x ∈ N p, (x : ℤ)
  set T := ∑ x ∈ Ico 1 p, (x : ℤ)
  rw [hRz] at hsplitz
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  -- 24 p A = p (p^2 - 1) - 24 R and 4 R < p (p - 1)
  have h4R : 4 * R < (p : ℤ) * ((p : ℤ) - 1) := by linarith
  have key : (p : ℤ) * (((p : ℤ) - 1) * ((p : ℤ) - 5)) < (p : ℤ) * (24 * A) := by
    rw [hpz] at h4R ⊢
    nlinarith
  exact lt_of_mul_lt_mul_left key hp0.le

end M515251



/-! Milestone 2 for mo-515251: for a nontrivial real-valued Dirichlet character `χ`, the value
`L(1, χ)` is a positive real number. -/

namespace M515251

open Complex Filter Topology DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- On the real half-line `x > 1`, the L-series of a real-valued sequence is real. -/
lemma LSeries_im_eq_zero {f : ℕ → ℂ} (hf : ∀ n, (f n).im = 0) (x : ℝ) :
    (LSeries f x).im = 0 := by
  have hterm : ∀ n, LSeries.term f x n =
      ((if n = 0 then 0 else (f n).re / (n : ℝ) ^ x : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_def, if_neg hn, if_neg hn]
      have hfn : f n = ((f n).re : ℂ) := by
        apply Complex.ext <;> simp [hf n]
      rw [hfn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
  rw [LSeries, tsum_congr hterm, ← Complex.ofReal_tsum, Complex.ofReal_im]

/-- For a nontrivial Dirichlet character with real values, `L(1, χ)` is a positive real number. -/
theorem LFunction_one_pos (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hreal : ∀ n : ℕ, (χ n).im = 0) :
    (LFunction χ 1).im = 0 ∧ 0 < (LFunction χ 1).re := by
  have hdiff := differentiable_LFunction hχ
  have hcont : Continuous fun x : ℝ => LFunction χ (x : ℂ) :=
    hdiff.continuous.comp Complex.continuous_ofReal
  -- realness on `x > 1`, then at `x = 1` by continuity
  have him_gt : ∀ x : ℝ, 1 < x → (LFunction χ x).im = 0 := by
    intro x hx
    rw [LFunction_eq_LSeries χ (by simpa using hx)]
    exact LSeries_im_eq_zero (fun n => hreal n) x
  have him_cont : Continuous fun x : ℝ => (LFunction χ (x : ℂ)).im :=
    Complex.continuous_im.comp hcont
  have him_ge : ∀ x : ℝ, 1 ≤ x → (LFunction χ x).im = 0 := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · -- limit from the right
      have hlim : Tendsto (fun x : ℝ => (LFunction χ (x : ℂ)).im) (𝓝[>] 1)
          (𝓝 (LFunction χ ((1 : ℝ) : ℂ)).im) := him_cont.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hev : (fun x : ℝ => (LFunction χ (x : ℂ)).im) =ᶠ[𝓝[>] 1] fun _ => 0 :=
        eventually_nhdsWithin_of_forall fun x hx => him_gt x hx
      have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
      simpa using this
    · exact him_gt x hx
  -- the real part `g`
  set g : ℝ → ℝ := fun x => (LFunction χ (x : ℂ)).re with hg
  have hgcont : Continuous g := Complex.continuous_re.comp hcont
  have hg_ne : ∀ x : ℝ, 1 ≤ x → g x ≠ 0 := by
    intro x hx h0
    apply LFunction_ne_zero_of_one_le_re χ (s := (x : ℂ)) (Or.inl hχ) (by simp [hx])
    apply Complex.ext
    · simpa [hg] using h0
    · simpa using him_ge x hx
  -- `L(x, χ) → 1` as `x → ∞`
  have habs : LSeries.abscissaOfAbsConv (χ ·) < ⊤ := by
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (x := 1) fun y hy => ?_) (EReal.coe_lt_top 1)
    exact χ.LSeriesSummable_of_one_lt_re (by simpa using hy)
  have hlimL : Tendsto (fun x : ℝ => LSeries (χ ·) (x : ℂ)) atTop (𝓝 (χ ((1 : ℕ) : ZMod N))) :=
    LSeries.tendsto_atTop habs
  have hlimg : Tendsto g atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => (LSeries (χ ·) (x : ℂ)).re) atTop (𝓝 (χ ((1 : ℕ) : ZMod N)).re) :=
      (Complex.continuous_re.tendsto _).comp hlimL
    have hχ1 : (χ ((1 : ℕ) : ZMod N)).re = 1 := by simp
    rw [hχ1] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [hg]
    rw [LFunction_eq_LSeries χ (by simpa using hx)]
  refine ⟨by simpa using him_ge 1 le_rfl, ?_⟩
  -- intermediate value theorem
  by_contra hneg
  push Not at hneg
  have hg1 : g 1 < 0 := lt_of_le_of_ne (by simpa [hg] using hneg) (hg_ne 1 le_rfl)
  obtain ⟨X, hX⟩ := (hlimg.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  set Y := max X 1
  have hY : 1 / 2 < g Y := hX Y (le_max_left _ _)
  have hIVT := intermediate_value_Icc (le_max_right X 1) hgcont.continuousOn
  obtain ⟨z, hz, hz0⟩ := hIVT ⟨hg1.le, by linarith⟩
  exact hg_ne z hz.1 hz0

end M515251



/-! Milestone 3 for mo-515251 (first part): on the unit circle, away from `1`,
`∑_{n ≥ 1} z^n / n = -log (1 - z)`. -/

namespace M515251

open Complex Filter Topology Finset
open scoped Real

/-- Partial sums of a geometric series on the unit circle (away from `1`) are bounded. -/
lemma norm_geom_sum_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (n : ℕ) :
    ‖∑ i ∈ range n, z ^ i‖ ≤ 2 / ‖z - 1‖ := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [geom_sum_eq hz1 n, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

/-- The partial sums of `∑ z^n / n` form a Cauchy sequence on the unit circle away from `1`. -/
lemma cauchySeq_log_series {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    CauchySeq fun n => ∑ i ∈ range n, z ^ i / i := by
  -- Dirichlet's test for `f i = 1 / (i + 1)` and `z_i = z ^ (i + 1)`
  have hanti : Antitone fun i : ℕ => (1 : ℝ) / (i + 1) := by
    intro a b hab
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hab 1
  have hf0 : Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : ∀ n, ‖∑ i ∈ range n, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    intro n
    have : ∑ i ∈ range n, z ^ (i + 1) = z * ∑ i ∈ range n, z ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this, norm_mul, hz, one_mul]
    exact norm_geom_sum_le hz hz1 n
  have hC := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hf0 hbound
  -- reindex: `∑_{i < n} z^(i+1)/(i+1) = ∑_{k < n+1} z^k / k`
  have heq : (fun n => ∑ i ∈ range n, ((1 : ℝ) / (i + 1)) • z ^ (i + 1)) =
      fun n => ∑ k ∈ range (n + 1), z ^ k / k := by
    funext n
    rw [sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero, Nat.cast_add, Nat.cast_one]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]
    push_cast
    ring
  rw [heq] at hC
  -- a shifted Cauchy sequence is Cauchy
  rw [Metric.cauchySeq_iff'] at hC ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hC ε hε
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := hN m (by omega)
  simpa using this

/-- On the unit circle away from `1`: `∑_{n ≥ 1} z^n / n = -log (1 - z)` (as a limit of partial
sums). -/
theorem tendsto_log_series {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun n => ∑ i ∈ range n, z ^ i / i) atTop (𝓝 (-log (1 - z))) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_log_series hz hz1)
  -- Abel's theorem
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (f := fun n : ℕ => z ^ n / n) hl
  -- inside the disc the power series is `-log (1 - r z)`
  have hinside : ∀ r : ℝ, 0 < r → r < 1 →
      (∑' n : ℕ, z ^ n / n * (r : ℂ) ^ n) = -log (1 - r * z) := by
    intro r hr0 hr1
    have hrz : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      exact hr1
    rw [← (hasSum_taylorSeries_neg_log hrz).tsum_eq]
    exact tsum_congr fun n => by rw [mul_pow]; ring
  -- continuity of `-log (1 - r z)` at `r = 1`
  have hslit : 1 - z ∈ slitPlane := by
    left
    have hre : z.re < 1 := by
      have h1 : z.re ≤ 1 := by
        have := Complex.re_le_norm z
        rw [hz] at this; exact this
      rcases h1.lt_or_eq with h | h
      · exact h
      · exfalso; apply hz1
        have him : z.im = 0 := by
          have h2 := Complex.sq_norm z
          rw [hz, Complex.normSq_apply] at h2
          nlinarith [sq_nonneg z.im]
        exact Complex.ext (by simp [h]) (by simp [him])
    simp only [sub_re, one_re]
    linarith
  have hcont : ContinuousAt (fun w : ℂ => -log (1 - w * z)) 1 := by
    apply ContinuousAt.neg
    apply ContinuousAt.clog
    · exact (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
    · simpa using hslit
  have hlim2 : Tendsto (fun r : ℝ => -log (1 - (r : ℂ) * z)) (𝓝[<] 1) (𝓝 (-log (1 - z))) := by
    have h := hcont.tendsto.comp (Complex.continuous_ofReal.tendsto (1 : ℝ))
    simp only [Complex.ofReal_one, one_mul, Function.comp_def] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun r : ℝ => ∑' n : ℕ, z ^ n / n * (r : ℂ) ^ n) (𝓝[<] 1) (𝓝 l) := by
    have h : Tendsto ((fun w : ℂ => ∑' n : ℕ, z ^ n / n * w ^ n) ∘ ofReal) (𝓝[<] (1 : ℝ)) (𝓝 l) :=
      habel.comp tendsto_map
    simpa [Function.comp_def] using h
  have hev : (fun r : ℝ => ∑' n : ℕ, z ^ n / n * (r : ℂ) ^ n) =ᶠ[𝓝[<] 1]
      fun r : ℝ => -log (1 - (r : ℂ) * z) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact hinside r hr.1 hr.2
  have : l = -log (1 - z) := tendsto_nhds_unique (hlim1.congr' hev) hlim2
  rw [← this]
  exact hl

/-- `1 - e^{iθ} = 2 sin(θ/2) (cos φ + i sin φ)` with `φ = θ/2 - π/2`. -/
lemma one_sub_exp_eq (u : ℝ) :
    1 - exp ((2 * u : ℝ) * I) =
      ((2 * Real.sin u : ℝ) : ℂ) * (Real.cos (u - π / 2) + Real.sin (u - π / 2) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  apply Complex.ext
  · simp only [sub_re, one_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul, Real.sin_sq]
    nlinarith [Real.sin_sq_add_cos_sq u]
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_two_mul]

/-- For `0 < θ < 2π`: `arg (1 - e^{iθ}) = (θ - π) / 2`. -/
lemma arg_one_sub_exp {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * π) :
    arg (1 - exp ((θ : ℂ) * I)) = (θ - π) / 2 := by
  have hu : θ = 2 * (θ / 2) := by ring
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have key := one_sub_exp_eq (θ / 2)
  rw [← hu] at key
  rw [key, arg_real_mul _ (by linarith), Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_cos_add_sin_mul_I]
  · ring
  · constructor <;> linarith [Real.pi_pos]

/-- The sawtooth series: `∑_{n ≥ 1} sin(nθ)/n = (π - θ)/2` for `0 < θ < 2π`. -/
theorem tendsto_sawtooth {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * π) :
    Tendsto (fun n => ∑ i ∈ range n, Real.sin (i * θ) / i) atTop (𝓝 ((π - θ) / 2)) := by
  set z : ℂ := exp ((θ : ℂ) * I) with hz
  have hz1 : ‖z‖ = 1 := by rw [hz, Complex.norm_exp_ofReal_mul_I]
  have hzne : z ≠ 1 := by
    intro h
    have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have key := one_sub_exp_eq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, ← hz, h, sub_self] at key
    rcases mul_eq_zero.mp key.symm with h1 | h1
    · have : 2 * Real.sin (θ / 2) = 0 := by exact_mod_cast h1
      linarith
    · have hre := congrArg Complex.re h1
      have him := congrArg Complex.im h1
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_re, add_im, mul_im,
        zero_im] at hre him
      have := Real.sin_sq_add_cos_sq (θ / 2 - π / 2)
      nlinarith
  have hlim := (Complex.continuous_im.tendsto _).comp (tendsto_log_series hz1 hzne)
  have him : (-log (1 - z)).im = (π - θ) / 2 := by
    rw [neg_im, log_im, hz, arg_one_sub_exp h0 h2]; ring
  rw [him] at hlim
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, im_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hz, ← Complex.exp_nat_mul]
  have : (i : ℂ) * ((θ : ℂ) * I) = ((i * θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [show ((Real.cos (i * θ) : ℂ) + (Real.sin (i * θ) : ℂ) * I) / (i : ℂ) =
        ((Real.cos (i * θ) / i : ℝ) : ℂ) + ((Real.sin (i * θ) / i : ℝ) : ℂ) * I by
          push_cast; ring]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
    ring

end M515251



/-! Milestone 3e for mo-515251: Abel's theorem for Dirichlet series. If `∑ c_n` converges, then
`∑ c_n n^{-t}` converges uniformly for `t ∈ [0, 1]`, so its sum is continuous at `t = 0`. -/

namespace M515251

open Filter Topology Finset

/-- Abel's inequality: for nonnegative antitone weights `f`,
`|∑_{i<n} f_i g_i| ≤ f_0 · max_k |∑_{i<k} g_i|`. -/
lemma abel_ineq (f g : ℕ → ℝ) (n : ℕ) (hf : ∀ i j, i ≤ j → f j ≤ f i) (hf0 : ∀ i, 0 ≤ f i)
    (B : ℝ) (hG : ∀ k ≤ n, |∑ i ∈ range k, g i| ≤ B) :
    |∑ i ∈ range n, f i * g i| ≤ f 0 * B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [range_zero, sum_empty, abs_zero]
    have := hG 0 le_rfl
    simp at this
    exact mul_nonneg (hf0 0) this
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hG 0 (Nat.zero_le _))
  have hparts := Finset.sum_range_by_parts f g n
  simp only [smul_eq_mul] at hparts
  rw [hparts]
  have htel : ∑ i ∈ range (n - 1), (f i - f (i + 1)) = f 0 - f (n - 1) := by
    rw [sum_range_sub']
  calc |f (n - 1) * ∑ i ∈ range n, g i -
        ∑ i ∈ range (n - 1), (f (i + 1) - f i) * ∑ j ∈ range (i + 1), g j|
      ≤ |f (n - 1) * ∑ i ∈ range n, g i| +
        |∑ i ∈ range (n - 1), (f (i + 1) - f i) * ∑ j ∈ range (i + 1), g j| := abs_sub _ _
    _ ≤ f (n - 1) * B + ∑ i ∈ range (n - 1), (f i - f (i + 1)) * B := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (hf0 _)]
          exact mul_le_mul_of_nonneg_left (hG n le_rfl) (hf0 _)
        · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
          rw [abs_mul, abs_of_nonpos (by linarith [hf i (i + 1) (Nat.le_succ i)])]
          have := hG (i + 1) (by simp at hi; omega)
          nlinarith [hf i (i + 1) (Nat.le_succ i)]
    _ = f 0 * B := by rw [← sum_mul, htel]; ring

/-- Abel's theorem for Dirichlet series, uniform version on `[0, 1]`: if the partial sums of `c`
converge, the partial sums of `c n * n^(-t)` converge uniformly on `[0, 1]`. -/
lemma uniformCauchy_dirichlet (c : ℕ → ℝ) (hc : CauchySeq fun n => ∑ i ∈ range n, c i) :
    UniformCauchySeqOn (fun N (t : ℝ) => ∑ i ∈ range N, c i * ((i : ℝ) + 1) ^ (-t)) atTop
      (Set.Icc 0 1) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N, hN⟩ := hc (ε / 4) (by linarith)
  refine ⟨N, fun m hm n hn t ht => ?_⟩
  -- symmetric: assume `n ≤ m` (other case by symmetry of `dist`)
  wlog hnm : n ≤ m generalizing m n
  · rw [dist_comm]; exact this n hn m hm (by omega)
  rw [Real.dist_eq, ← sum_range_add_sum_Ico _ hnm, add_sub_cancel_left, sum_Ico_eq_sum_range]
  -- weights `((n + i) + 1)^(-t)` are antitone, in `[0, 1]`
  have hw : ∀ i j : ℕ, i ≤ j → ((((n + j : ℕ) : ℝ) + 1) ^ (-t)) ≤ (((n + i : ℕ) : ℝ) + 1) ^ (-t) := by
    intro i j hij
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith [(Nat.cast_le (α := ℝ)).mpr hij]) (by linarith [ht.1])
  have hw0 : ∀ i : ℕ, 0 ≤ (((n + i : ℕ) : ℝ) + 1) ^ (-t) := fun i => by positivity
  have hw1 : (((n + 0 : ℕ) : ℝ) + 1) ^ (-t) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]) (by linarith [ht.1])
  have hG : ∀ k ≤ m - n, |∑ i ∈ range k, c (n + i)| ≤ ε / 2 := by
    intro k hk
    have h3 := hN (n + k) (by omega)
    have h4 := hN n hn
    rw [Real.dist_eq] at h3 h4
    have e : ∑ i ∈ range k, c (n + i) =
        ∑ i ∈ range (n + k), c i - ∑ i ∈ range n, c i := by
      rw [← sum_range_add_sum_Ico _ (Nat.le_add_right n k), sum_Ico_eq_sum_range]
      simp
    rw [e]
    rw [abs_lt] at h3 h4
    rw [abs_le]
    constructor <;> linarith
  have := abel_ineq (fun i => (((n + i : ℕ) : ℝ) + 1) ^ (-t)) (fun i => c (n + i)) (m - n)
    hw hw0 (ε / 2) hG
  calc |∑ i ∈ range (m - n), c (n + i) * (((n + i : ℕ) : ℝ) + 1) ^ (-t)|
      = |∑ i ∈ range (m - n), (((n + i : ℕ) : ℝ) + 1) ^ (-t) * c (n + i)| := by
        congr 1; exact sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ (((n + 0 : ℕ) : ℝ) + 1) ^ (-t) * (ε / 2) := this
    _ ≤ 1 * (ε / 2) := by gcongr
    _ < ε := by linarith

end M515251

namespace M515251

open Complex Filter Topology Finset HurwitzZeta
open scoped Real

/-- **The value `sinZeta x 1 = π (1/2 - x)`** for `0 < x < 1` (the missing `k = 0` case of the
Bernoulli formulas in Mathlib). -/
theorem sinZeta_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    sinZeta (x : UnitAddCircle) 1 = (π * (1 / 2 - x) : ℝ) := by
  set θ := 2 * π * x with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ < 2 * π := by rw [hθ]; nlinarith [Real.pi_pos]
  -- the shifted coefficients
  set c : ℕ → ℝ := fun i => Real.sin (2 * π * x * (i + 1)) / (i + 1) with hc
  have hsaw := tendsto_sawtooth hθ0 hθ2
  have hcsum : Tendsto (fun n => ∑ i ∈ range n, c i) atTop (𝓝 (π * (1 / 2 - x))) := by
    have h1 : (π - θ) / 2 = π * (1 / 2 - x) := by rw [hθ]; ring
    rw [h1] at hsaw
    have h2 := hsaw.comp (tendsto_add_atTop_nat 1)
    refine h2.congr (fun n => ?_)
    simp only [Function.comp_apply, hc]
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, zero_div, add_zero, Nat.cast_add,
      Nat.cast_one]
    exact sum_congr rfl fun i _ => by rw [hθ]; ring_nf
  have hcauchy : CauchySeq fun n => ∑ i ∈ range n, c i := hcsum.cauchySeq
  have hU := uniformCauchy_dirichlet c hcauchy
  set F : ℕ → ℝ → ℝ := fun N t => ∑ i ∈ range N, c i * ((i : ℝ) + 1) ^ (-t) with hF
  -- pointwise limits exist; call them `G`
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ g, Tendsto (fun N => F N t) atTop (𝓝 g) := fun t ht =>
    cauchySeq_tendsto_of_complete (hU.cauchySeq ht)
  choose! G hG using hpt
  have hUG : TendstoUniformlyOn F G atTop (Set.Icc 0 1) :=
    hU.tendstoUniformlyOn_of_tendsto fun t ht => hG t ht
  have hFcont : ∀ N, ContinuousOn (F N) (Set.Icc 0 1) := by
    intro N
    apply Continuous.continuousOn
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul
      (continuous_const.rpow continuous_neg fun _ => Or.inl (by positivity))
  have hGcont : ContinuousOn G (Set.Icc 0 1) :=
    hUG.continuousOn (Eventually.of_forall hFcont).frequently
  -- `G 0` is the sawtooth value
  have hG0 : G 0 = π * (1 / 2 - x) := by
    have := hG 0 ⟨le_rfl, zero_le_one⟩
    refine tendsto_nhds_unique this (hcsum.congr fun N => ?_)
    simp only [hF, neg_zero, Real.rpow_zero, mul_one]
  -- for `t ∈ (0, 1]`, `sinZeta x (1 + t) = G t`
  have hGt : ∀ t : ℝ, 0 < t → t ≤ 1 → sinZeta (x : UnitAddCircle) (1 + t) = (G t : ℂ) := by
    intro t ht0 ht1
    have hs : 1 < (1 + (t : ℂ)).re := by simp [ht0]
    have hsum := hasSum_nat_sinZeta x hs
    -- drop the vanishing `n = 0` term
    rw [← hasSum_nat_add_iff' 1] at hsum
    simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, Real.sin_zero,
      Complex.ofReal_zero, zero_div, sub_zero] at hsum
    have hterm : ∀ i : ℕ, (Real.sin (2 * π * x * ((i + 1 : ℕ) : ℝ)) : ℂ) /
        (((i + 1 : ℕ) : ℂ) ^ (1 + (t : ℂ))) = ((c i * ((i : ℝ) + 1) ^ (-t) : ℝ) : ℂ) := by
      intro i
      have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have e0 : (((i + 1 : ℕ) : ℂ)) = (((i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      have e1 : ((1 : ℂ) + (t : ℂ)) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
      rw [e0, e1, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_div]
      congr 1
      simp only [hc]
      rw [Real.rpow_add hpos, Real.rpow_one, Real.rpow_neg hpos.le]
      push_cast
      field_simp
    simp_rw [hterm] at hsum
    have h1 := hsum.tendsto_sum_nat
    have h2 : Tendsto (fun N => ((F N t : ℝ) : ℂ)) atTop (𝓝 ((G t : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hG t ⟨ht0.le, ht1⟩)
    refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
    simp only [hF, Complex.ofReal_sum]
  -- continuity of `sinZeta` at `1`
  have hcz : ContinuousAt (fun t : ℝ => sinZeta (x : UnitAddCircle) (1 + t)) 0 :=
    ((differentiableAt_sinZeta _).continuous.comp
      (continuous_const.add Complex.continuous_ofReal)).continuousAt
  have hlimz : Tendsto (fun t : ℝ => sinZeta (x : UnitAddCircle) (1 + t)) (𝓝[>] 0)
      (𝓝 (sinZeta (x : UnitAddCircle) 1)) := by
    have h := hcz.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  have hlimG : Tendsto (fun t : ℝ => ((G t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 ((G 0 : ℝ) : ℂ)) := by
    have hw : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := by
      have := (hGcont 0 ⟨le_rfl, zero_le_one⟩).tendsto
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
        exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
      exact this.mono_left hle
    exact (Complex.continuous_ofReal.tendsto _).comp hw
  have hev : (fun t : ℝ => sinZeta (x : UnitAddCircle) (1 + t)) =ᶠ[𝓝[>] 0]
      fun t => ((G t : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hGt t ht.1 ht.2.le
  rw [tendsto_nhds_unique (hlimz.congr' hev) hlimG, hG0]

end M515251


namespace M515251

open Complex Filter Topology Finset HurwitzZeta ZMod
open scoped Real

section Glue

variable (p : ℕ) [hp : Fact p.Prime]

/-- The quadratic character modulo `p`, as a Dirichlet character. -/
noncomputable def chi : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma chi_apply (a : ZMod p) : chi p a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := rfl

lemma chi_natCast (x : ℕ) : chi p (x : ZMod p) = ((legendreSym p x : ℤ) : ℂ) := by
  rw [chi_apply, legendreSym]
  congr 2
  push_cast; rfl

lemma chi_im (a : ZMod p) : (chi p a).im = 0 := by
  rw [chi_apply]; simp

lemma chi_zero : chi p 0 = 0 := by
  rw [chi_apply, quadraticChar_zero]; simp

lemma chi_ne_one (hp2 : p ≠ 2) : chi p ≠ 1 := by
  intro h
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hF
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h1 := congrArg (fun χ : DirichletCharacter ℂ p => χ a) h
  simp only [chi_apply, ha] at h1
  rw [MulChar.one_apply (Ne.isUnit ha0)] at h1
  norm_num at h1

lemma chi_neg_one (h3 : p % 4 = 3) : chi p (-1) = -1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [chi_apply, quadraticChar_neg_one hF, ZMod.card, ZMod.χ₄_nat_three_mod_four h3]
  simp

lemma chi_neg (h3 : p % 4 = 3) (a : ZMod p) : chi p (-a) = -chi p a := by
  rw [show -a = -1 * a by ring, map_mul, chi_neg_one p h3]; ring

lemma chi_sq_of_ne_zero {a : ZMod p} (ha : a ≠ 0) : chi p a * chi p a = 1 := by
  rw [← map_mul, chi_apply, ← sq, quadraticChar_sq_one' ha]; simp

/-- The Fourier transform of the (odd, quadratic) character: `𝓕 χ = -τ χ`. -/
lemma dft_chi (h3 : p % 4 = 3) (k : ZMod p) :
    𝓕 (chi p) k = -(gaussSum (chi p) stdAddChar) * chi p k := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  rw [DirichletCharacter.fourierTransform_eq_gaussSum_mulShift]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [chi_zero, mul_zero, neg_zero, AddChar.mulShift_zero]
    simp only [gaussSum, AddChar.one_apply, mul_one]
    exact MulChar.sum_eq_zero_of_ne_one (chi_ne_one p hp2)
  · have hu : (-k) ≠ 0 := neg_ne_zero.mpr hk
    have key := gaussSum_mulShift (chi p) stdAddChar (Units.mk0 (-k) hu)
    simp only [Units.val_mk0] at key
    -- multiply both sides by `chi (-k)` (which squares to `1`)
    have hsq := chi_sq_of_ne_zero p hu
    calc gaussSum (chi p) (stdAddChar.mulShift (-k))
        = chi p (-k) * (chi p (-k) * gaussSum (chi p) (stdAddChar.mulShift (-k))) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = chi p (-k) * gaussSum (chi p) stdAddChar := by rw [key]
      _ = -(gaussSum (chi p) stdAddChar) * chi p k := by rw [chi_neg p h3]; ring

/-- Linearity of `ZMod.LFunction` in a scalar. -/
lemma LFunction_const_mul' (c : ℂ) (Φ : ZMod p → ℂ) (s : ℂ) :
    ZMod.LFunction (fun k => c * Φ k) s = c * ZMod.LFunction Φ s := by
  simp only [ZMod.LFunction, mul_sum]
  congr 1 with j
  ring

/-- `sinZeta (toAddCircle j) 1 = π (1/2 - j/p)` for `j ≠ 0`. -/
lemma sinZeta_toAddCircle_one {j : ZMod p} (hj : j ≠ 0) :
    sinZeta (toAddCircle j) 1 = (π * (1 / 2 - (j.val : ℝ) / p) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hv0 : 0 < j.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero j).mpr hj)
  have hv1 : j.val < p := ZMod.val_lt j
  rw [toAddCircle_apply]
  apply sinZeta_one
  · positivity
  · rw [div_lt_one hp0]; exact_mod_cast hv1

/-- The key evaluation: `L(1, 𝓕 χ) = (I π / p) * ∑_j χ(j) j.val`. -/
lemma LFunction_dft_one (h3 : p % 4 = 3) :
    ZMod.LFunction (𝓕 (chi p)) 1 =
      I * (π / p) * ∑ j : ZMod p, chi p j * (j.val : ℂ) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  rw [ZMod.LFunction_dft _ (Or.inl (chi_zero p))]
  simp only [expZeta, mul_add, sum_add_distrib]
  -- the cosine part cancels
  have hcos : ∑ j : ZMod p, chi p j * cosZeta (toAddCircle (-j)) 1 = 0 := by
    set g : ZMod p → ℂ := fun j => chi p j * cosZeta (toAddCircle (-j)) 1 with hg
    have hswap : ∑ j : ZMod p, g (-j) = ∑ j : ZMod p, g j :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun j => rfl)
    have hodd : ∀ j, g (-j) = -g j := by
      intro j
      simp only [hg, neg_neg, chi_neg p h3, map_neg, cosZeta_neg]
      ring
    simp only [hodd, sum_neg_distrib] at hswap
    have : (2 : ℂ) * ∑ j : ZMod p, g j = 0 := by linear_combination -hswap
    simpa using this
  rw [hcos, zero_add]
  -- the sine part
  have hsin : ∀ j : ZMod p, chi p j * (I * sinZeta (toAddCircle (-j)) 1) =
      I * (-(π / 2 : ℂ) * chi p j + (π / p) * (chi p j * (j.val : ℂ))) := by
    intro j
    rw [map_neg, sinZeta_neg]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [chi_zero]
    · rw [sinZeta_toAddCircle_one p hj]
      push_cast
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      field_simp
      ring
  rw [sum_congr rfl fun j _ => hsin j, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    MulChar.sum_eq_zero_of_ne_one (chi_ne_one p hp2)]
  ring

/-- The character sum over `ZMod p` agrees with `S p` from milestone 1. -/
lemma sum_chi_val_eq_S : ∑ j : ZMod p, chi p j * (j.val : ℂ) = ((S p : ℤ) : ℂ) := by
  unfold S
  push_cast
  have hrange : ∑ j : ZMod p, chi p j * (j.val : ℂ) =
      ∑ x ∈ range p, chi p (x : ZMod p) * (x : ℂ) := by
    refine Finset.sum_nbij' (fun j => j.val) (fun x => (x : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro j _; simp [ZMod.val_lt]
    · intro x _; simp
    · intro j _; simp
    · intro x hx; simp only [mem_range] at hx; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
    · intro j _; simp
  rw [hrange, range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.out.pos]
  simp only [Nat.cast_zero, chi_zero, zero_mul, zero_add, Nat.zero_add]
  refine sum_congr rfl fun x _ => ?_
  rw [chi_natCast]; ring

/-- **Milestone 5**: Gauss's sign `τ = i √p` implies `S < 0`. -/
theorem S_neg_of_gauss (h3 : p % 4 = 3)
    (hτ : gaussSum (chi p) stdAddChar = I * (Real.sqrt p : ℂ)) : S p < 0 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  have hpos := LFunction_one_pos (chi p) (chi_ne_one p hp2) (fun n => chi_im p _)
  set L := DirichletCharacter.LFunction (chi p) 1
  -- `L(1, 𝓕 χ) = -τ L(1, χ)`
  have h1 : ZMod.LFunction (𝓕 (chi p)) 1 = -(gaussSum (chi p) stdAddChar) * L := by
    have : 𝓕 (chi p) = fun k => -(gaussSum (chi p) stdAddChar) * chi p k :=
      funext (dft_chi p h3)
    rw [this, LFunction_const_mul']
    rfl
  have h2 := LFunction_dft_one p h3
  rw [h1, sum_chi_val_eq_S, hτ] at h2
  -- multiply by `-I`: `-√p L = (π/p) S`
  have h4 : -((Real.sqrt p : ℂ)) * L = ((π / p * (S p : ℝ) : ℝ) : ℂ) := by
    push_cast
    linear_combination (-I) * h2 - ((Real.sqrt p : ℂ) * L + (π / p) * (S p : ℂ)) * Complex.I_mul_I
  have hre := congrArg Complex.re h4
  have hLim : L.im = 0 := hpos.1
  simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hLim,
    mul_zero] at hre
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hπ : 0 < π / p := by positivity
  have hneg : π / p * (S p : ℝ) < 0 := by rw [← hre]; nlinarith [hpos.2]
  have hS : (S p : ℝ) < 0 := by
    by_contra h; push Not at h; nlinarith
  exact_mod_cast hS

end Glue

end M515251



/-! Gauss sign, part G1: Gaussian binomial coefficients in `ℤ[X]` and the alternating-sum identity
`∑_{k ≤ 2r} (-1)^k [2r, k]_X = ∏_{j < r} (1 - X^(2j+1))`. -/

namespace M515251

open Polynomial Finset

/-- Gaussian binomial coefficients, by the Pascal recursion. -/
noncomputable def qb : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => qb m k + X ^ (k + 1) * qb m (k + 1)

@[simp] lemma qb_zero_right (m : ℕ) : qb m 0 = 1 := by cases m <;> rfl

@[simp] lemma qb_zero_succ (k : ℕ) : qb 0 (k + 1) = 0 := rfl

lemma qb_succ_succ (m k : ℕ) : qb (m + 1) (k + 1) = qb m k + X ^ (k + 1) * qb m (k + 1) := rfl

lemma qb_eq_zero_of_lt : ∀ {m k : ℕ}, m < k → qb m k = 0
  | 0, k + 1, _ => rfl
  | m + 1, k + 1, h => by
    rw [qb_succ_succ, qb_eq_zero_of_lt (by omega), qb_eq_zero_of_lt (by omega)]
    simp

lemma one_sub_X_pow_ne_zero {n : ℕ} (hn : n ≠ 0) : (1 - X ^ n : ℤ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun q : ℤ[X] => q.coeff n) h
  simp [coeff_one, coeff_X_pow, hn] at this

/-- The two ratio identities, proved together by induction on `m`:
`(R)  (1 - X^(k+1)) [m+1, k+1] = (1 - X^(m+1)) [m, k]` and
`(R') (1 - X^(k+1)) [m, k+1] = (1 - X^(m-k)) [m, k]`. -/
lemma qb_ratio (m : ℕ) :
    (∀ k, (1 - X ^ (k + 1)) * qb (m + 1) (k + 1) = (1 - X ^ (m + 1)) * qb m k) ∧
    (∀ k, (1 - X ^ (k + 1)) * qb m (k + 1) = (1 - X ^ (m - k)) * qb m k) := by
  -- `(R)` at level `m` follows from `(R')` at level `m`
  have R_of_R' : ∀ m, (∀ k, (1 - X ^ (k + 1)) * qb m (k + 1) = (1 - X ^ (m - k)) * qb m k) →
      ∀ k, (1 - X ^ (k + 1)) * qb (m + 1) (k + 1) = (1 - X ^ (m + 1)) * qb m k := by
    intro m hR' k
    rw [qb_succ_succ]
    rcases le_or_gt k m with hkm | hkm
    · have h := hR' k
      have hX : (X : ℤ[X]) ^ (m + 1) = X ^ (k + 1) * X ^ (m - k) := by
        rw [← pow_add]; congr 1; omega
      calc (1 - X ^ (k + 1)) * (qb m k + X ^ (k + 1) * qb m (k + 1))
          = (1 - X ^ (k + 1)) * qb m k + X ^ (k + 1) * ((1 - X ^ (k + 1)) * qb m (k + 1)) := by
            ring
        _ = (1 - X ^ (k + 1)) * qb m k + X ^ (k + 1) * ((1 - X ^ (m - k)) * qb m k) := by rw [h]
        _ = (1 - X ^ (m + 1)) * qb m k := by rw [hX]; ring
    · rw [qb_eq_zero_of_lt hkm, qb_eq_zero_of_lt (by omega)]
      simp
  induction m with
  | zero =>
    have hR' : ∀ k, (1 - X ^ (k + 1)) * qb 0 (k + 1) = (1 - X ^ (0 - k)) * qb 0 k := by
      intro k
      rcases k with _ | k
      · simp
      · simp
    exact ⟨R_of_R' 0 hR', hR'⟩
  | succ m ih =>
    obtain ⟨hR, hR'⟩ := ih
    have hR'succ : ∀ k, (1 - X ^ (k + 1)) * qb (m + 1) (k + 1) =
        (1 - X ^ (m + 1 - k)) * qb (m + 1) k := by
      intro k
      rcases k with _ | j
      · have := hR 0
        simpa using this
      · -- cancel the nonzero factor `1 - X^(j+1)`
        apply mul_left_cancel₀ (one_sub_X_pow_ne_zero (n := j + 1) (by omega))
        calc (1 - X ^ (j + 1)) * ((1 - X ^ (j + 1 + 1)) * qb (m + 1) (j + 1 + 1))
            = (1 - X ^ (j + 1)) * ((1 - X ^ (m + 1)) * qb m (j + 1)) := by rw [hR (j + 1)]
          _ = (1 - X ^ (m + 1)) * ((1 - X ^ (j + 1)) * qb m (j + 1)) := by ring
          _ = (1 - X ^ (m + 1)) * ((1 - X ^ (m - j)) * qb m j) := by rw [hR' j]
          _ = (1 - X ^ (m + 1 - (j + 1))) * ((1 - X ^ (j + 1)) * qb (m + 1) (j + 1)) := by
            rw [hR j, show m + 1 - (j + 1) = m - j by omega]; ring
          _ = (1 - X ^ (j + 1)) * ((1 - X ^ (m + 1 - (j + 1))) * qb (m + 1) (j + 1)) := by ring
    exact ⟨R_of_R' (m + 1) hR'succ, hR'succ⟩

/-- The alternating sum `f m = ∑_{k ≤ m} (-1)^k [m, k]`. -/
noncomputable def qalt (m : ℕ) : ℤ[X] := ∑ k ∈ range (m + 1), (-1) ^ k * qb m k

lemma qalt_succ (n : ℕ) :
    qalt (n + 1) = ∑ k ∈ range (n + 1), (-1) ^ k * (X ^ k - 1) * qb n k := by
  set A := ∑ k ∈ range (n + 1), (-1 : ℤ[X]) ^ k * qb n k with hA
  set B := ∑ k ∈ range (n + 1), (-1 : ℤ[X]) ^ k * X ^ k * qb n k with hB
  -- the shifted sum
  have hshift : ∑ k ∈ range (n + 1), (-1 : ℤ[X]) ^ k * X ^ (k + 1) * qb n (k + 1) = 1 - B := by
    have h1 := sum_range_succ' (fun j => (-1 : ℤ[X]) ^ j * X ^ j * qb n j) (n + 1)
    have h2 := sum_range_succ (fun j => (-1 : ℤ[X]) ^ j * X ^ j * qb n j) (n + 1)
    rw [qb_eq_zero_of_lt (show n < n + 1 by omega), mul_zero, add_zero] at h2
    simp only [pow_zero, mul_one, qb_zero_right, pow_succ] at h1
    rw [h2] at h1
    have h3 : ∑ k ∈ range (n + 1), (-1 : ℤ[X]) ^ k * X ^ (k + 1) * qb n (k + 1) =
        -∑ k ∈ range (n + 1), (-1) ^ k * -1 * (X ^ k * X) * qb n (k + 1) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [h3]
    linear_combination h1
  have hmain : qalt (n + 1) = B - A := by
    unfold qalt
    rw [sum_range_succ', qb_zero_right]
    simp only [qb_succ_succ, mul_add, sum_add_distrib, pow_zero, mul_one]
    have e1 : ∑ k ∈ range (n + 1), (-1 : ℤ[X]) ^ (k + 1) * qb n k = -A := by
      rw [hA, ← sum_neg_distrib]
      exact sum_congr rfl fun k _ => by ring
    have e2 : ∑ k ∈ range (n + 1), (-1 : ℤ[X]) ^ (k + 1) * (X ^ (k + 1) * qb n (k + 1)) =
        -(1 - B) := by
      rw [← hshift, ← sum_neg_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [e1, e2]
    ring
  rw [hmain, hA, hB, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- The recursion `f (m + 2) = (1 - X^(m+1)) f m`. -/
lemma qalt_add_two (m : ℕ) : qalt (m + 2) = (1 - X ^ (m + 1)) * qalt m := by
  rw [qalt_succ, sum_range_succ']
  simp only [pow_zero, sub_self, mul_zero, zero_mul, add_zero]
  unfold qalt
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have := (qb_ratio m).1 j
  calc (-1) ^ (j + 1) * (X ^ (j + 1) - 1) * qb (m + 1) (j + 1)
      = (-1) ^ j * ((1 - X ^ (j + 1)) * qb (m + 1) (j + 1)) := by ring
    _ = (-1) ^ j * ((1 - X ^ (m + 1)) * qb m j) := by rw [this]
    _ = (1 - X ^ (m + 1)) * ((-1) ^ j * qb m j) := by ring

/-- **Gauss's alternating sum**: `∑_{k ≤ 2r} (-1)^k [2r, k] = ∏_{j < r} (1 - X^(2j+1))`. -/
theorem qalt_two_mul (r : ℕ) : qalt (2 * r) = ∏ j ∈ range r, (1 - X ^ (2 * j + 1)) := by
  induction r with
  | zero => simp [qalt]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by ring, qalt_add_two, ih, prod_range_succ]
    ring

section Eval

open Complex
open scoped Real

variable (p : ℕ) [hp : Fact p.Prime]

/-- The primitive `p`-th root of unity `ζ = e^{2πi/p}`. -/
noncomputable def zeta : ℂ := exp (2 * π * I / p)

lemma zeta_prim : IsPrimitiveRoot (zeta p) p := Complex.isPrimitiveRoot_exp p hp.out.ne_zero

lemma zeta_ne_zero : zeta p ≠ 0 := Complex.exp_ne_zero _

/-- `ω = ζ^{-2}`. -/
noncomputable def omega : ℂ := ((zeta p) ^ 2)⁻¹

lemma omega_pow_p : (omega p) ^ p = 1 := by
  rw [omega, inv_pow, ← pow_mul, mul_comm, pow_mul, (zeta_prim p).pow_eq_one, one_pow, inv_one]

lemma omega_pow_ne_one (hp2 : p ≠ 2) {j : ℕ} (hj0 : 0 < j) (hjp : j < p) : (omega p) ^ j ≠ 1 := by
  intro h
  rw [omega, inv_pow, inv_eq_one, ← pow_mul] at h
  have hdvd := (zeta_prim p).pow_eq_one_iff_dvd _ |>.mp h
  have hcop : Nat.Coprime p 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
  have := hcop.dvd_of_dvd_mul_left hdvd
  have := Nat.le_of_dvd hj0 this
  omega

/-- `[p-1, k]` evaluated at `ω`. -/
noncomputable def gv (k : ℕ) : ℂ := aeval (omega p) (qb (p - 1) k)

/-- `[p-1, k]_ω = (-1)^k ζ^{k(k+1)}`. -/
lemma gv_eq (hp2 : p ≠ 2) : ∀ k, k ≤ p - 1 → gv p k = (-1) ^ k * (zeta p) ^ (k * (k + 1)) := by
  intro k
  induction k with
  | zero => intro _; simp [gv]
  | succ k ih =>
    intro hk
    have hrat := congrArg (aeval (omega p)) ((qb_ratio (p - 1)).2 k)
    simp only [map_mul, map_sub, map_one, map_pow, aeval_X] at hrat
    set u := (omega p) ^ (k + 1) with hu
    have hu1 : u ≠ 1 := omega_pow_ne_one p hp2 (by omega) (by omega)
    have hu0 : u ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (zeta_ne_zero p)))
    have hcomp : (omega p) ^ (p - 1 - k) = u⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [hu, ← pow_add, show p - 1 - k + (k + 1) = p by omega, omega_pow_p]
    rw [hcomp] at hrat
    have hsub : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    have hstep : gv p (k + 1) = -u⁻¹ * gv p k := by
      apply mul_left_cancel₀ hsub
      unfold gv
      rw [hrat]
      field_simp
      ring
    have huinv : u⁻¹ = (zeta p) ^ (2 * (k + 1)) := by
      rw [hu, omega, inv_pow, inv_inv, ← pow_mul]
    rw [hstep, huinv, ih (by omega)]
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring, pow_add, pow_succ]
    ring

/-- **G3**: `∑_{k < p} ζ^{k(k+1)} = ∏_{j < h} (1 - ω^{2j+1})`, `p = 2h + 1`. -/
theorem sum_zeta_pronic (hp2 : p ≠ 2) :
    ∑ k ∈ range p, (zeta p) ^ (k * (k + 1)) =
      ∏ j ∈ range ((p - 1) / 2), (1 - (omega p) ^ (2 * j + 1)) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hmain := congrArg (aeval (omega p)) (qalt_two_mul ((p - 1) / 2))
  rw [show 2 * ((p - 1) / 2) = p - 1 by omega] at hmain
  simp only [qalt, map_sum, map_mul, map_pow, map_neg, map_one, map_prod, map_sub, aeval_X] at hmain
  rw [← hmain, show p - 1 + 1 = p by omega]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ p - 1 := by simp at hk; omega
  change _ = (-1) ^ k * gv p k
  rw [gv_eq p hp2 k hk', ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

end Eval

end M515251


namespace M515251

open Complex Finset
open scoped Real

section Sign

variable (p : ℕ) [hp : Fact p.Prime]

lemma psi_nat (n : ℕ) : (ZMod.stdAddChar (n : ZMod p) : ℂ) = (zeta p) ^ n := by
  have := ZMod.stdAddChar_coe (N := p) (n : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this, zeta, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma sum_range_zmod (f : ZMod p → ℂ) :
    ∑ k ∈ range p, f (k : ZMod p) = ∑ a : ZMod p, f a := by
  refine Finset.sum_nbij' (fun k => (k : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; simp
  · intro a _; simp [ZMod.val_lt]
  · intro k hk; simp only [mem_range] at hk; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  · intro a _; simp
  · intro k _; rfl

/-- **G4** (completing the square). -/
lemma complete_square (hp2 : p ≠ 2) :
    (zeta p) ^ (((p + 1) / 2) ^ 2) * ∑ k ∈ range p, (zeta p) ^ (k * (k + 1)) =
      ∑ a : ZMod p, ZMod.stdAddChar (a ^ 2) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  set c := (p + 1) / 2 with hcdef
  have hc : (2 : ZMod p) * (c : ZMod p) = 1 := by
    have : ((2 * c : ℕ) : ZMod p) = ((p + 1 : ℕ) : ZMod p) := by congr 1; omega
    push_cast at this
    rw [this, ZMod.natCast_self, zero_add]
  rw [mul_sum]
  have hterm : ∀ k : ℕ, (zeta p) ^ (c ^ 2) * (zeta p) ^ (k * (k + 1)) =
      ZMod.stdAddChar (((k : ZMod p) + (c : ZMod p)) ^ 2) := by
    intro k
    rw [← pow_add, ← psi_nat]
    congr 1
    push_cast
    linear_combination -(k : ZMod p) * hc
  rw [sum_congr rfl fun k _ => hterm k]
  rw [sum_range_zmod p (fun a => ZMod.stdAddChar ((a + (c : ZMod p)) ^ 2))]
  exact Fintype.sum_equiv (Equiv.addRight (c : ZMod p)) _ _ (fun a => rfl)

/-- **G7**: the sum of `ψ(a²)` is the quadratic Gauss sum. -/
lemma sum_psi_sq (hp2 : p ≠ 2) :
    ∑ a : ZMod p, ZMod.stdAddChar (a ^ 2) = gaussSum (chi p) ZMod.stdAddChar := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [← Finset.sum_fiberwise univ (fun a : ZMod p => a ^ 2) (fun a => ZMod.stdAddChar (a ^ 2))]
  have hfib : ∀ b : ZMod p, ∑ a ∈ univ with a ^ 2 = b, ZMod.stdAddChar (a ^ 2) =
      ((quadraticChar (ZMod p) b : ℂ) + 1) * ZMod.stdAddChar b := by
    intro b
    rw [sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]]
    rw [sum_const, nsmul_eq_mul]
    congr 1
    have := quadraticChar_card_sqrts hF b
    have hset : ({x : ZMod p | x ^ 2 = b}.toFinset) = univ.filter (fun a : ZMod p => a ^ 2 = b) := by
      ext x; simp
    rw [hset] at this
    exact_mod_cast this
  rw [sum_congr rfl fun b _ => hfib b]
  simp only [add_mul, one_mul, sum_add_distrib]
  have hzero : ∑ b : ZMod p, (ZMod.stdAddChar b : ℂ) = 0 := by
    apply AddChar.sum_eq_zero_of_ne_one
    intro h
    have h1 := congrArg (fun ψ : AddChar (ZMod p) ℂ => ψ 1) h
    simp only [AddChar.one_apply] at h1
    have := psi_nat p 1
    rw [Nat.cast_one, pow_one] at this
    rw [this] at h1
    exact (zeta_prim p).ne_one hp.out.one_lt h1
  rw [hzero, add_zero]
  rfl

/-- One factor: `1 - ω^t = (ζ^t)⁻¹ · 2i sin(2πt/p)`. -/
lemma factor_eq (t : ℕ) :
    1 - (omega p) ^ t = ((zeta p) ^ t)⁻¹ * (2 * I * (Real.sin (2 * π * t / p) : ℂ)) := by
  have hz : (zeta p) ^ t = exp (((2 * π * t / p : ℝ) : ℂ) * I) := by
    rw [zeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsin : (2 * I * (Real.sin (2 * π * t / p) : ℂ)) =
      (zeta p) ^ t - ((zeta p) ^ t)⁻¹ := by
    rw [hz, ← Complex.exp_neg, Complex.ofReal_sin, Complex.sin]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hω : (omega p) ^ t = (((zeta p) ^ t)⁻¹) ^ 2 := by
    rw [omega, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hne : (zeta p) ^ t ≠ 0 := pow_ne_zero _ (zeta_ne_zero p)
  rw [hsin, hω]
  field_simp

/-- **G5**: the product becomes a product of sines. -/
lemma prod_form (hp2 : p ≠ 2) :
    (zeta p) ^ (((p + 1) / 2) ^ 2) * ∏ j ∈ range ((p - 1) / 2), (1 - (omega p) ^ (2 * j + 1)) =
      ∏ j ∈ range ((p - 1) / 2), (2 * I * (Real.sin (2 * π * (2 * j + 1 : ℕ) / p) : ℂ)) := by
  have hpodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  set h := (p - 1) / 2 with hh
  rw [prod_congr rfl fun j _ => factor_eq p (2 * j + 1), prod_mul_distrib, ← mul_assoc]
  have hodd : ∑ j ∈ range h, (2 * j + 1) = h ^ 2 := by
    induction h with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have hinv : ∏ j ∈ range h, ((zeta p) ^ (2 * j + 1))⁻¹ = ((zeta p) ^ (h ^ 2))⁻¹ := by
    rw [prod_inv_distrib, prod_pow_eq_pow_sum, hodd]
  rw [hinv]
  have hc : (p + 1) / 2 = h + 1 := by omega
  have hp' : p = 2 * h + 1 := by omega
  have hsq : ((p + 1) / 2) ^ 2 = h ^ 2 + p := by
    calc ((p + 1) / 2) ^ 2 = (h + 1) ^ 2 := by rw [hc]
      _ = h ^ 2 + (2 * h + 1) := by ring
      _ = h ^ 2 + p := by rw [← hp']
  rw [hsq, pow_add, (zeta_prim p).pow_eq_one, mul_one,
    mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero p)), one_mul]

/-- **G6**: for `p ≡ 3 (mod 4)` the product of sines is `i` times a positive real. -/
lemma prod_sin_pos (h3 : p % 4 = 3) :
    ∃ x : ℝ, 0 < x ∧ ∏ j ∈ range ((p - 1) / 2),
      (2 * I * (Real.sin (2 * π * (2 * j + 1 : ℕ) / p) : ℂ)) = I * x := by
  set r := (p - 3) / 4 with hr
  have hp_eq : p = 4 * r + 3 := by omega
  have hh : (p - 1) / 2 = 2 * r + 1 := by omega
  rw [hh]
  set s : ℕ → ℝ := fun j => Real.sin (2 * π * (2 * j + 1 : ℕ) / p) with hs
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpR : (p : ℝ) = 4 * r + 3 := by exact_mod_cast hp_eq
  -- positive sines for `j ≤ r`
  have hpos : ∀ j ∈ range (r + 1), 0 < s j := by
    intro j hj
    simp only [mem_range] at hj
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hp0]
      have : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * r + 1 := by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * r + 1)
      nlinarith [Real.pi_pos]
  -- negative sines for `r < j ≤ 2r`
  have hneg : ∀ j ∈ Ico (r + 1) (2 * r + 1), 0 < -s j := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlo : ((2 * r + 3 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * r + 3 ≤ 2 * j + 1)
    have hhi : ((2 * j + 1 : ℕ) : ℝ) ≤ ((4 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ 4 * r + 1)
    push_cast at hlo hhi
    have hθ : s j = -Real.sin (2 * π * (2 * j + 1 : ℕ) / p - π) := by
      simp only [hs]; rw [Real.sin_sub_pi]; ring
    rw [hθ, neg_neg]
    apply Real.sin_pos_of_pos_of_lt_pi
    · rw [sub_pos, lt_div_iff₀ hp0]; push_cast; nlinarith [Real.pi_pos]
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp0]; push_cast; nlinarith [Real.pi_pos]
  -- assemble
  have hsplit : ∏ j ∈ range (2 * r + 1), s j =
      (∏ j ∈ range (r + 1), s j) * ((-1) ^ r * ∏ j ∈ Ico (r + 1) (2 * r + 1), -s j) := by
    rw [← prod_range_mul_prod_Ico s (by omega : r + 1 ≤ 2 * r + 1)]
    congr 1
    rw [prod_neg, Nat.card_Ico, show 2 * r + 1 - (r + 1) = r by omega, ← mul_assoc,
      ← pow_add, ← two_mul, pow_mul]
    norm_num
  set Q := (∏ j ∈ range (r + 1), s j) * ∏ j ∈ Ico (r + 1) (2 * r + 1), -s j with hQ
  have hQpos : 0 < Q := mul_pos (prod_pos hpos) (prod_pos hneg)
  refine ⟨2 ^ (2 * r + 1) * Q, by positivity, ?_⟩
  rw [prod_mul_distrib, prod_const, card_range]
  have hprod : ∏ j ∈ range (2 * r + 1), ((Real.sin (2 * π * (2 * j + 1 : ℕ) / p) : ℂ)) =
      ((∏ j ∈ range (2 * r + 1), s j : ℝ) : ℂ) := (Complex.ofReal_prod _ _).symm
  rw [hprod, hsplit]
  have hreal : (∏ j ∈ range (r + 1), s j) * ((-1) ^ r * ∏ j ∈ Ico (r + 1) (2 * r + 1), -s j) =
      (-1) ^ r * Q := by rw [hQ]; ring
  have hIpow : (2 * I) ^ (2 * r + 1) = 2 ^ (2 * r + 1) * ((-1) ^ r * I) := by
    rw [mul_pow, pow_succ I, pow_mul I, Complex.I_sq]
  rw [hreal, hIpow]
  have h1 : ((-1 : ℂ) ^ r) * ((-1) ^ r) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg]; simp
  push_cast
  linear_combination (2 ^ (2 * r + 1) * I * (Q : ℂ)) * h1

/-- **Gauss's sign theorem** for `p ≡ 3 (mod 4)`: `τ = i √p`. -/
theorem gauss_sign (h3 : p % 4 = 3) :
    gaussSum (chi p) ZMod.stdAddChar = I * (Real.sqrt p : ℂ) := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  obtain ⟨x, hx0, hx⟩ := prod_sin_pos p h3
  have hτ : gaussSum (chi p) ZMod.stdAddChar = I * x := by
    rw [← sum_psi_sq p hp2, ← complete_square p hp2, sum_zeta_pronic p hp2, prod_form p hp2, hx]
  -- `τ² = -p`
  have hsq := gaussSum_sq (chi_ne_one p hp2)
    ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ))
    (ZMod.isPrimitive_stdAddChar p)
  rw [show (chi p) (-1) = -1 from chi_neg_one p h3, ZMod.card, hτ] at hsq
  have hx2 : x ^ 2 = p := by
    have h' : (x : ℂ) ^ 2 = (p : ℂ) := by
      linear_combination -hsq + (x : ℂ) ^ 2 * Complex.I_sq
    exact_mod_cast h'
  have hxs : x = Real.sqrt p := by
    rw [← hx2, Real.sqrt_sq hx0.le]
  rw [hτ, hxs]

end Sign

/-- **mo-515251**: for a prime `p ≡ 3 (mod 4)`, `(p - 1)(p - 5) < 24 F(p)`. -/
theorem mo_515251 (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) :
    ((p : ℤ) - 1) * ((p : ℤ) - 5) < 24 * (F p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h3
  exact of_S_neg p hp2 (S_neg_of_gauss p h3 (gauss_sign p h3))

end M515251


theorem OMA.solution : type_of% @OMA.S_mo_515251.main := by
  intro p hp h3
  exact M515251.mo_515251 p hp h3
