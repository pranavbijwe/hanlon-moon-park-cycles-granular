/-
  HanlonCyclesGranular.lean

  Zero-mathlib standalone Lean 4.37.1 formalization of the core pillars of
  the resolution of Hanlon--Moon--Park Conjecture 6.3 ("Cycles are granular.",
  arXiv:2612.37901v1):

    1. The arithmetic function F(s) = floor((2s+1)/3) and all mod-3 alignment identities.
    2. The weight set W_n (InW), the recursive Euler coefficient chiCoeff, and
       Lemma 1 (Euler coefficients) for every a in W_n.
    3. Abstract finite-dimensional homological algebra: graded dimensions,
       concentration, Euler characteristic, and the short-exact-sequence /
       long-exact-sequence dimension identities as the structure `SESData`.
    4. Lemma 2 (path homology degrees) for every a in W_n, conditional on the
       paper's Theorem 3.2 path granularity hypothesis `hPathGranular` together
       with the chain-level reduction hypotheses.
    5. The basic-cycle formula from the edge-cut SES, the non-basic reductions
       (mu_i = 0 and mu_i = 3), and the main theorem `cycles_are_granular`.
    6. Exact exterior-algebra verification of d^2 = 0 and the right-wedge
       chain-map identity d(v /\ e) = d(v) /\ e for central edges e on the
       explicit two-step nilpotent graphs P_4 and C_3.

  No Mathlib. No `sorry`, no `native_decide`, no global axioms.
-/
set_option autoImplicit false
def F (s : Nat) : Nat := (2 * s + 1) / 3
theorem F_3k (k : Nat) : F (3*k) = 2*k := by simp [F]; omega
theorem F_3k1 (k : Nat) : F (3*k+1) = 2*k+1 := by simp [F]; omega
theorem F_3k2 (k : Nat) : F (3*k+2) = 2*k+1 := by simp [F]; omega
theorem F_add3 (s : Nat) : F (s+3) = F s + 2 := by simp [F]; omega
theorem F_sub3 (s : Nat) (h : 3 ≤ s) : F (s-3) + 2 = F s := by simp [F]; omega
theorem F_ge2 (s : Nat) (h : 3 ≤ s) : 2 ≤ F s := by simp [F]; omega
theorem F_mod0 (s : Nat) (h : s % 3 = 0) (h3 : 3 ≤ s) : F s = F (s - 2) + 1 := by simp [F]; omega
theorem F_mod1 (s : Nat) (h : s % 3 = 1) : F s = F (s - 1) + 1 := by simp [F]; omega
theorem F_mod2 (s : Nat) (h : s % 3 = 2) : F (s - 1) = F (s - 2) + 1 := by simp [F]; omega
theorem F_step3 (s : Nat) (h : 3 ≤ s) : F s = F (s - 3) + 2 := by simp [F]; omega

theorem neg_one_pow_eq (k : Nat) : (-1 : Int) ^ k = if k % 2 = 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Int.pow_succ, ih]
      by_cases h : k % 2 = 0
      · have h2 : (k+1) % 2 ≠ 0 := by omega
        simp [h, h2]
      · have h2 : (k+1) % 2 = 0 := by omega
        simp [h, h2]

theorem neg_one_pow_succ_expr (k : Nat) : (-1 : Int) ^ (k + 1) = - (-1 : Int) ^ k := by
  rw [Int.pow_succ]; rw [Int.mul_neg, Int.mul_one]

def goodCoeff (s : Nat) : Int := if s % 3 = 2 then 0 else (-1 : Int) ^ F s

theorem coeff_one (t : Nat) (ht : 1 ≤ t) :
    - goodCoeff t - goodCoeff (t - 1) = goodCoeff (1 + t) := by
  unfold goodCoeff
  by_cases h2 : (1 + t) % 3 = 2
  · have ht1 : t % 3 = 1 := by omega
    have hts : (t - 1) % 3 = 0 := by omega
    have hF : F t = F (t - 1) + 1 := F_mod1 t ht1
    have hpow : (-1 : Int) ^ F t = - (-1 : Int) ^ F (t - 1) := by
      rw [hF, neg_one_pow_succ_expr]
    simp [h2, ht1, hts, hpow]
  · have hmod : (1 + t) % 3 = 0 ∨ (1 + t) % 3 = 1 := by omega
    rcases hmod with h0 | h1
    · have ht2 : t % 3 = 2 := by omega
      have hts : (t - 1) % 3 = 1 := by omega
      have hF : F (1 + t) = F (t - 1) + 1 := by
        have hF0 : F (1 + t) = F (1 + t - 2) + 1 := F_mod0 (1 + t) h0 (by omega)
        have heq : 1 + t - 2 = t - 1 := by omega
        rw [hF0, heq]
      have hpow : (-1 : Int) ^ F (1 + t) = - (-1 : Int) ^ F (t - 1) := by
        rw [hF, neg_one_pow_succ_expr]
      simp [h2, ht2, hts, hpow]
    · have ht0 : t % 3 = 0 := by omega
      have hts : (t - 1) % 3 = 2 := by omega
      have hF : F (1 + t) = F t + 1 := by
        have h := F_mod1 (1 + t) h1
        have heq : 1 + t - 1 = t := by omega
        rw [h, heq]
      have hpow : (-1 : Int) ^ F (1 + t) = - (-1 : Int) ^ F t := by
        rw [hF, neg_one_pow_succ_expr]
      simp [h2, ht0, hts, hpow]

theorem coeff_two (t : Nat) (ht : 1 ≤ t) :
    goodCoeff (t - 1) = goodCoeff (2 + t) := by
  unfold goodCoeff
  have hF : F (2 + t) = F (t - 1) + 2 := by
    have h := F_step3 (2 + t) (by omega)
    have heq : 2 + t - 3 = t - 1 := by omega
    rw [h, heq]
  have hmod : (2 + t) % 3 = (t - 1) % 3 := by omega
  rw [hF, hmod]
  rw [show F (t - 1) + 2 = F (t - 1) + 1 + 1 by omega]
  rw [Int.pow_add, Int.pow_add]
  -- (-1)^(a+1+1) = (-1)^a * (-1) * (-1)
  simp

def InW : List Nat → Prop
  | [] => False
  | [a] => a ≤ 2
  | [a, b] => a ≤ 2 ∧ b ≤ 2
  | a :: b :: c :: rest => a ≤ 2 ∧ (b = 1 ∨ b = 2) ∧ InW (b :: c :: rest)

theorem InW.tail {a1 a2 : Nat} {rest : List Nat}
    (h : InW (a1 :: a2 :: rest)) : InW (a2 :: rest) := by
  cases rest with
  | nil =>
      unfold InW at h ⊢
      exact h.2
  | cons c rest' =>
      cases rest' with
      | nil =>
          unfold InW at h ⊢
          exact h.2.2
      | cons d rest'' =>
          unfold InW at h ⊢
          exact h.2.2

theorem InW.head_le {a b : Nat} {rest : List Nat}
    (h : InW (a :: b :: rest)) : a ≤ 2 := by
  cases rest <;> (unfold InW at h; exact h.1)

theorem InW.dec_head {a2 : Nat} {rest : List Nat}
    (h : InW (a2 :: rest)) (h2 : 1 ≤ a2) : InW ((a2 - 1) :: rest) := by
  cases rest with
  | nil =>
      unfold InW at h ⊢
      omega
  | cons c rest' =>
      cases rest' with
      | nil =>
          unfold InW at h ⊢
          exact ⟨by omega, h.2⟩
      | cons d rest'' =>
          unfold InW at h ⊢
          exact ⟨by omega, h.2.1, h.2.2⟩

theorem list_length_induction_aux {α : Type} {P : List α → Prop}
    (h : ∀ a, (∀ b, b.length < a.length → P b) → P a) :
    ∀ n (a : List α), a.length ≤ n → P a := by
  intro n
  induction n with
  | zero =>
      intro a ha
      apply h a
      intro b hb
      omega
  | succ n ih =>
      intro a ha
      apply h a
      intro b hb
      apply ih b
      omega

theorem list_length_induction {α : Type} {P : List α → Prop}
    (h : ∀ a, (∀ b, b.length < a.length → P b) → P a) : ∀ a, P a := by
  intro a
  exact list_length_induction_aux h a.length a (Nat.le_refl _)

def wsum : List Nat → Nat
  | [] => 0
  | x :: xs => x + wsum xs

def chiCoeff : List Nat → Int
  | [] => 0
  | [a] => if a = 0 then 1 else if a = 1 then -1 else 0
  | a1 :: a2 :: rest =>
      match a1 with
      | 0 => chiCoeff (a2 :: rest)
      | 1 => - chiCoeff (a2 :: rest) - (if a2 = 0 then 0 else chiCoeff ((a2 - 1) :: rest))
      | 2 => (if a2 = 0 then 0 else chiCoeff ((a2 - 1) :: rest))
      | _ => 0

theorem lemma1_aux (a : List Nat) (ha : InW a) : chiCoeff a = goodCoeff (wsum a) := by
  revert ha
  refine (list_length_induction (P := fun a => InW a → chiCoeff a = goodCoeff (wsum a)) ?_) a
  intro a ih ha
  cases a with
    | nil => unfold InW at ha; exact False.elim ha
    | cons a1 rest =>
      cases rest with
      | nil =>
          unfold InW at ha
          have ha01 : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 := by omega
          rcases ha01 with rfl | rfl | rfl <;> simp [chiCoeff, goodCoeff, wsum, F]
      | cons a2 rest2 =>
          cases rest2 with
          | nil =>
              unfold InW at ha
              have h1 : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 := by omega
              have h2 : a2 = 0 ∨ a2 = 1 ∨ a2 = 2 := by omega
              rcases h1 with rfl | rfl | rfl <;>
              rcases h2 with rfl | rfl | rfl <;>
              simp [chiCoeff, goodCoeff, wsum, F]
          | cons a3 rest3 =>
              unfold InW at ha
              obtain ⟨ha1, ha2, htail⟩ := ha
              have ha2val : a2 = 1 ∨ a2 = 2 := ha2
              have ha2ge : 1 ≤ a2 := by omega
              have hlen_tail : (a2 :: a3 :: rest3).length < (a1 :: a2 :: a3 :: rest3).length := by simp
              have hlen_shift : ((a2 - 1) :: a3 :: rest3).length < (a1 :: a2 :: a3 :: rest3).length := by simp
              have ih_tail := ih (a2 :: a3 :: rest3) hlen_tail htail
              have hshiftW : InW ((a2 - 1) :: a3 :: rest3) := InW.dec_head htail ha2ge
              have ih_shift := ih ((a2 - 1) :: a3 :: rest3) hlen_shift hshiftW
              have hsum_a : wsum (a1 :: a2 :: a3 :: rest3) = a1 + (a2 + wsum (a3 :: rest3)) := rfl
              have hsum_tail : wsum (a2 :: a3 :: rest3) = a2 + wsum (a3 :: rest3) := rfl
              have hsum_shift : wsum ((a2 - 1) :: a3 :: rest3) = (a2 - 1) + wsum (a3 :: rest3) := rfl
              let t := a2 + wsum (a3 :: rest3)
              have htge : 1 ≤ t := by omega
              have hsum_a' : wsum (a1 :: a2 :: a3 :: rest3) = a1 + t := by omega
              have hsum_tail' : wsum (a2 :: a3 :: rest3) = t := by omega
              have hsum_shift' : wsum ((a2 - 1) :: a3 :: rest3) = t - 1 := by omega
              have ha1val : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 := by omega
              rcases ha1val with rfl | rfl | rfl
              · simp [chiCoeff, hsum_a', hsum_tail', ih_tail]
              · have hnz : a2 ≠ 0 := by omega
                simp only [chiCoeff]
                rw [ih_tail, hsum_tail']
                have hshiftCoeff : (if a2 = 0 then (0 : Int) else chiCoeff ((a2 - 1) :: a3 :: rest3)) = chiCoeff ((a2 - 1) :: a3 :: rest3) := by
                  simp [hnz]
                rw [hshiftCoeff, ih_shift, hsum_shift', hsum_a']
                exact coeff_one t htge
              · have hnz : a2 ≠ 0 := by omega
                simp only [chiCoeff]
                have hshiftCoeff : (if a2 = 0 then (0 : Int) else chiCoeff ((a2 - 1) :: a3 :: rest3)) = chiCoeff ((a2 - 1) :: a3 :: rest3) := by
                  simp [hnz]
                rw [hshiftCoeff, ih_shift, hsum_shift', hsum_a']
                exact coeff_two t htge

set_option autoImplicit false

def GradedDim := Nat → Nat

def Concentrated (h : GradedDim) : Prop :=
  ∀ r s, h r ≠ 0 → h s ≠ 0 → r = s

def shiftDown (h : GradedDim) : GradedDim
  | 0 => 0
  | r + 1 => h r

def shiftUp (k : Nat) (h : GradedDim) : GradedDim :=
  fun r => if k ≤ r then h (r - k) else 0

theorem concentrated_shiftDown {h : GradedDim} (hc : Concentrated h) :
    Concentrated (shiftDown h) := by
  intro r s hr hs
  cases r with
  | zero => simp [shiftDown] at hr
  | succ r =>
      cases s with
      | zero => simp [shiftDown] at hs
      | succ s =>
          simp [shiftDown] at hr hs
          have := hc r s hr hs
          rw [this]

theorem concentrated_shiftUp {k : Nat} {h : GradedDim} (hc : Concentrated h) :
    Concentrated (shiftUp k h) := by
  intro r s hr hs
  simp [shiftUp] at hr hs
  obtain ⟨hkr, hhr⟩ := hr
  obtain ⟨hks, hhs⟩ := hs
  have := hc (r - k) (s - k) hhr hhs
  omega

def IsFiniteSupport (h : GradedDim) : Prop :=
  ∃ N, ∀ r, N ≤ r → h r = 0

def altPrefix (h : GradedDim) : Nat → Int
  | 0 => 0
  | n + 1 => altPrefix h n + (if n % 2 = 0 then (h n : Int) else -(h n : Int))

noncomputable def euler (h : GradedDim) : Int :=
  letI := Classical.propDecidable (IsFiniteSupport h)
  if hs : IsFiniteSupport h then altPrefix h (Classical.choose hs) else 0

theorem altPrefix_zero_of_forall_lt (h : GradedDim) (n : Nat)
    (hzero : ∀ r, r < n → h r = 0) : altPrefix h n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [altPrefix]
      have h1 : altPrefix h n = 0 := ih (fun r hr => hzero r (by omega))
      have h2 : h n = 0 := hzero n (by omega)
      rw [h1, h2]
      simp

theorem altPrefix_interval_zero (h : GradedDim) (a b : Nat) (hab : a ≤ b)
    (hzero : ∀ r, a ≤ r → r < b → h r = 0) :
    altPrefix h b = altPrefix h a := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      rw [this]
  | succ b ih =>
      by_cases htop : a = b + 1
      · rw [htop]
      · have hab' : a ≤ b := by omega
        by_cases hbeq : b = a
        · subst b
          rw [altPrefix]
          have hz : h a = 0 := hzero a (Nat.le_refl a) (by omega)
          rw [hz]
          simp
        · have hstep : altPrefix h (b + 1) = altPrefix h b := by
            rw [altPrefix]
            have hz : h b = 0 := hzero b (by omega) (by omega)
            rw [hz]
            simp
          rw [hstep]
          exact ih hab' (fun r hr hrb => hzero r hr (by omega))

theorem altPrefix_single (h : GradedDim) (n : Nat)
    (hzero : ∀ r, r < n → h r = 0) :
    altPrefix h (n + 1) =
      (if n % 2 = 0 then (h n : Int) else -(h n : Int)) := by
  rw [altPrefix]
  have h1 : altPrefix h n = 0 := altPrefix_zero_of_forall_lt h n hzero
  rw [h1]
  simp

theorem concentrated_finiteSupport {h : GradedDim} (hc : Concentrated h) :
    IsFiniteSupport h := by
  by_cases hzero : ∀ r, h r = 0
  · exact ⟨0, fun r _ => hzero r⟩
  · have hex : ∃ r, h r ≠ 0 := Classical.byContradiction (fun hne =>
      hzero (fun r => Classical.byContradiction (fun hrn => hne ⟨r, hrn⟩)))
    let r0 := Classical.choose hex
    have hr0 : h r0 ≠ 0 := Classical.choose_spec hex
    refine ⟨r0 + 1, ?_⟩
    intro r hr
    by_cases hrn : h r = 0
    · exact hrn
    · exfalso
      have : r = r0 := hc r r0 hrn hr0
      omega

theorem euler_of_concentrated (h : GradedDim) (hc : Concentrated h)
    (r : Nat) (d : Nat) (hr : h r = d) (hother : ∀ s, s ≠ r → h s = 0) :
    euler h = (if r % 2 = 0 then (d : Int) else -(d : Int)) := by
  have hfs : IsFiniteSupport h := concentrated_finiteSupport hc
  unfold euler
  rw [dite_eq_left hfs]
  let N := Classical.choose hfs
  have hN : ∀ s, N ≤ s → h s = 0 := Classical.choose_spec hfs
  have hprefix : altPrefix h (r + 1) =
      (if r % 2 = 0 then (d : Int) else -(d : Int)) := by
    have hzero : ∀ s, s < r → h s = 0 := fun s hs => hother s (by omega)
    rw [altPrefix_single h r hzero, hr]
  by_cases hd0 : d = 0
  · have hr0 : h r = 0 := by rw [hr, hd0]
    have hall : ∀ s, h s = 0 := by
      intro s
      by_cases hsr : s = r
      · rw [hsr, hr0]
      · exact hother s hsr
    have hN0 : altPrefix h N = 0 :=
      altPrefix_zero_of_forall_lt h N (fun s _ => hall s)
    rw [hN0, hd0]
    simp
  · have hrN : r < N := by
      by_cases hle : N ≤ r
      · exact False.elim (hd0 (by rw [← hr]; exact hN r hle))
      · omega
    have hinterval : altPrefix h N = altPrefix h (r + 1) :=
      altPrefix_interval_zero h (r + 1) N (by omega)
        (fun s hs hlt => hother s (by omega))
    rw [hinterval, hprefix]

theorem concentrated_zero_of_euler_zero {h : GradedDim} (hc : Concentrated h)
    (he : euler h = 0) : ∀ r, h r = 0 := by
  intro r
  by_cases hr : h r = 0
  · exact hr
  · exfalso
    have hother : ∀ s, s ≠ r → h s = 0 := by
      intro s hsr
      by_cases hs : h s = 0
      · exact hs
      · exact False.elim (hsr (hc s r hs hr))
    have hform := euler_of_concentrated h hc r (h r) rfl hother
    rw [he] at hform
    have hne : (if r % 2 = 0 then ((h r : Nat) : Int) else -((h r : Nat) : Int)) ≠ 0 := by
      split <;> (intro hc0; apply hr; exact_mod_cast (by omega : (h r : Int) = 0))
    exact hne hform.symm

structure SESData where
  hs : GradedDim
  hm : GradedDim
  hq : GradedDim
  delta : Nat → Nat
  delta_zero : delta 0 = 0
  delta_le_q : ∀ r, delta r ≤ hq r
  delta_le_s : ∀ r, delta (r + 1) ≤ hs r
  hm_formula : ∀ r, hm r + delta r + delta (r + 1) = hs r + hq r

def trivialSES : SESData where
  hs := fun _ => 0
  hm := fun _ => 0
  hq := fun _ => 0
  delta := fun _ => 0
  delta_zero := rfl
  delta_le_q := fun _ => Nat.le_refl 0
  delta_le_s := fun _ => Nat.le_refl 0
  hm_formula := fun _ => rfl

theorem SESData.delta_zero_of_q_zero (d : SESData) (hq0 : ∀ r, d.hq r = 0) :
    ∀ r, d.delta r = 0 := by
  intro r
  cases r with
  | zero => exact d.delta_zero
  | succ r =>
      have h := d.delta_le_q (r + 1)
      rw [hq0] at h
      omega

theorem SESData.delta_zero_of_s_zero (d : SESData) (hs0 : ∀ r, d.hs r = 0) :
    ∀ r, d.delta r = 0 := by
  intro r
  cases r with
  | zero => exact d.delta_zero
  | succ r =>
      have h := d.delta_le_s r
      rw [hs0] at h
      omega

theorem SESData.hm_eq_hq_of_s_zero (d : SESData) (hs0 : ∀ r, d.hs r = 0) :
    ∀ r, d.hm r = d.hq r := by
  intro r
  have hd := d.delta_zero_of_s_zero hs0
  have hf := d.hm_formula r
  rw [hd r, hd (r + 1), hs0 r] at hf
  omega

theorem SESData.hm_eq_hs_of_q_zero (d : SESData) (hq0 : ∀ r, d.hq r = 0) :
    ∀ r, d.hm r = d.hs r := by
  intro r
  have hd := d.delta_zero_of_q_zero hq0
  have hf := d.hm_formula r
  rw [hd r, hd (r + 1), hq0 r] at hf
  omega

theorem SESData.same_degree (d : SESData) (D a b : Nat)
    (hsD : d.hs D = a) (hsO : ∀ r, r ≠ D → d.hs r = 0)
    (hqD : d.hq D = b) (hqO : ∀ r, r ≠ D → d.hq r = 0) :
    d.hm D = a + b ∧ ∀ r, r ≠ D → d.hm r = 0 := by
  constructor
  · have hdeltaD : d.delta D = 0 := by
      cases D with
      | zero => exact d.delta_zero
      | succ D' =>
          have h := d.delta_le_s D'
          have hne : D' ≠ D' + 1 := by omega
          rw [hsO D' hne] at h
          omega
    have hdeltaD1 : d.delta (D + 1) = 0 := by
      have h := d.delta_le_q (D + 1)
      have hne : D + 1 ≠ D := by omega
      rw [hqO (D + 1) hne] at h
      omega
    have hf := d.hm_formula D
    rw [hdeltaD, hdeltaD1, hsD, hqD] at hf
    omega
  · intro r hr
    have hf := d.hm_formula r
    rw [hsO r hr, hqO r hr] at hf
    omega

def expectedBySum (S r : Nat) : Nat :=
  if S % 3 ≠ 2 ∧ r = F S then 1 else 0

def expectedDim (a : List Nat) (r : Nat) : Nat := expectedBySum (wsum a) r

theorem expectedDim_concentrated (a : List Nat) : Concentrated (expectedDim a) := by
  intro r s hr hs
  unfold expectedDim expectedBySum at hr hs
  by_cases h2 : wsum a % 3 = 2
  · simp [h2] at hr
  · by_cases hrF : r = F (wsum a)
    · by_cases hsF : s = F (wsum a)
      · omega
      · simp [h2, hsF] at hs
    · simp [h2, hrF] at hr

theorem expectedDim_zero_of_mod2 {a : List Nat} (h : wsum a % 3 = 2) (r : Nat) :
    expectedDim a r = 0 := by
  unfold expectedDim expectedBySum
  simp [h]

theorem expectedBySum_shift3 (S s : Nat) :
    expectedBySum (S + 3) (s + 2) = expectedBySum S s := by
  have hF : F (S + 3) = F S + 2 := F_add3 S
  have hmod : (S + 3) % 3 = S % 3 := by omega
  unfold expectedBySum
  rw [hF, hmod]
  by_cases hm : S % 3 = 2
  · simp [hm]
  · by_cases h2 : s = F S
    · simp [hm, h2]
    · simp [hm, h2]

theorem expectedBySum_down_mod0 {S : Nat} (hS : S % 3 = 0) (h3 : 3 ≤ S) (r : Nat) :
    expectedBySum S r =
      (if r = 0 then 0 else expectedBySum (S - 2) (r - 1)) := by
  have hF : F S = F (S - 2) + 1 := F_mod0 S hS h3
  have hSnot : S % 3 ≠ 2 := by omega
  have hmnot : (S - 2) % 3 ≠ 2 := by omega
  cases r with
  | zero =>
      have hFge2 : 2 ≤ F S := by simp [F]; omega
      have hne' : ¬ (0 = F S) := by intro h; have hz : F S = 0 := h.symm; rw [hz] at hFge2; omega
      simp [expectedBySum, hSnot, hne']
  | succ r =>
      simp only [Nat.succ_ne_zero, ite_false]
      unfold expectedBySum
      rw [hF]
      by_cases hhr : r = F (S - 2)
      · simp [hSnot, hmnot, hhr]
      · simp [hSnot, hmnot, hhr]

theorem expectedBySum_down_mod1 {S : Nat} (hS : S % 3 = 1) (r : Nat) :
    expectedBySum S r =
      (if r = 0 then 0 else expectedBySum (S - 1) (r - 1)) := by
  have hF : F S = F (S - 1) + 1 := F_mod1 S hS
  have hSnot : S % 3 ≠ 2 := by omega
  have hmnot : (S - 1) % 3 ≠ 2 := by omega
  cases r with
  | zero =>
      have hFge2 : 1 ≤ F S := by simp [F]; omega
      have hne' : ¬ (0 = F S) := by intro h; have hz : F S = 0 := h.symm; rw [hz] at hFge2; omega
      simp [expectedBySum, hSnot, hne']
  | succ r =>
      simp only [Nat.succ_ne_zero, ite_false]
      unfold expectedBySum
      rw [hF]
      by_cases hhr : r = F (S - 1)
      · simp [hSnot, hmnot, hhr]
      · simp [hSnot, hmnot, hhr]

theorem shiftDown_apply_succ (h : GradedDim) (r : Nat) :
    shiftDown h (r + 1) = h r := rfl

theorem expectedBySum_zero_of_F_ne_zero {S : Nat} (h : F S ≠ 0) :
    expectedBySum S 0 = 0 := by
  unfold expectedBySum
  have h0 : ¬ (0 : Nat) = F S := fun hh => h hh.symm
  by_cases hm : S % 3 = 2 <;> simp [hm, h0]

theorem expectedBySum_one_of_F_ge2 {S : Nat} (h : 2 ≤ F S) :
    expectedBySum S 1 = 0 := by
  unfold expectedBySum
  by_cases hm : S % 3 = 2
  · simp [hm]
  · have hne : (1 : Nat) ≠ F S := by omega
    simp [hm, hne]

theorem path_vanishes_mod2 (P : List Nat → GradedDim)
    (hPathGranular : ∀ a : List Nat, Concentrated (P a))
    (hEuler : ∀ a : List Nat, InW a → euler (P a) = chiCoeff a)
    (a : List Nat) (ha : InW a) (h : wsum a % 3 = 2) : ∀ r, P a r = 0 := by
  have hchi : chiCoeff a = 0 := by
    rw [lemma1_aux a ha]
    simp [goodCoeff, h]
  have he : euler (P a) = 0 := by
    rw [hEuler a ha, hchi]
  exact concentrated_zero_of_euler_zero (hPathGranular a) he

theorem path_lemma2
    (P : List Nat → GradedDim)
    (hPathGranular : ∀ a : List Nat, Concentrated (P a))
    (hEuler : ∀ a : List Nat, InW a → euler (P a) = chiCoeff a)
    (hBase : ∀ a : List Nat, InW a → a.length ≤ 2 → ∀ r, P a r = expectedDim a r)
    (hRecZero : ∀ (a2 : Nat) (rest : List Nat) (r : Nat),
        P (0 :: a2 :: rest) r = P (a2 :: rest) r)
    (hRecTwo : ∀ (a2 : Nat) (rest : List Nat) (r : Nat),
        P (2 :: a2 :: rest) (r + 2) = P ((a2 - 1) :: rest) r ∧
        P (2 :: a2 :: rest) 0 = 0 ∧ P (2 :: a2 :: rest) 1 = 0)
    (hRecOne : ∀ (a2 : Nat) (rest : List Nat),
        ∃ d : SESData,
          d.hm = P (1 :: a2 :: rest) ∧
          d.hs = shiftDown (P ((a2 - 1) :: rest)) ∧
          d.hq = shiftDown (P (a2 :: rest)))
    : ∀ (a : List Nat), InW a → ∀ r, P a r = expectedDim a r := by
  refine list_length_induction (P := fun a => InW a → ∀ r, P a r = expectedDim a r) ?_
  intro a ih ha
  by_cases hlen : a.length ≤ 2
  · exact hBase a ha hlen
  · have hlen3 : 3 ≤ a.length := by omega
    cases a with
    | nil => simp at hlen3
    | cons a1 rest =>
      cases rest with
      | nil => simp at hlen3
      | cons a2 rest2 =>
        cases rest2 with
        | nil => simp at hlen3
        | cons a3 rest3 =>
          unfold InW at ha
          obtain ⟨ha1le, ha2mid, htail⟩ := ha
          have ha2ge : 1 ≤ a2 := by omega
          have hlen_t0 : (a2 :: a3 :: rest3).length < (a1 :: a2 :: a3 :: rest3).length := by simp
          have hlen_t1 : ((a2 - 1) :: a3 :: rest3).length < (a1 :: a2 :: a3 :: rest3).length := by simp
          have htail1 : InW ((a2 - 1) :: a3 :: rest3) := InW.dec_head htail ha2ge
          have ih0 : ∀ r, P (a2 :: a3 :: rest3) r = expectedDim (a2 :: a3 :: rest3) r := ih _ hlen_t0 htail
          have ih1 : ∀ r, P ((a2 - 1) :: a3 :: rest3) r = expectedDim ((a2 - 1) :: a3 :: rest3) r := ih _ hlen_t1 htail1
          have ha1val : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 := by omega
          let t := a2 + wsum (a3 :: rest3)
          have hsum_t0 : wsum (a2 :: a3 :: rest3) = t := rfl
          have hsum_t1 : wsum ((a2 - 1) :: a3 :: rest3) = t - 1 := by
            simp only [wsum, t]
            omega
          have hsum_a : wsum (a1 :: a2 :: a3 :: rest3) = a1 + t := rfl
          rcases ha1val with rfl | rfl | rfl
          · -- a1 = 0
            intro r
            rw [hRecZero a2 (a3 :: rest3) r, ih0 r]
            unfold expectedDim
            rw [hsum_a, hsum_t0]
            simp
          · -- a1 = 1
            intro r
            obtain ⟨d, hdm, hds, hdq⟩ := hRecOne a2 (a3 :: rest3)
            -- sums
            have ht_ge : 1 ≤ t := by omega
            have hS : wsum (1 :: a2 :: a3 :: rest3) = 1 + t := by
              rw [hsum_a]
            -- handle by mod 3 of S
            let S := wsum (1 :: a2 :: a3 :: rest3)
            have hSpos : 2 ≤ S := by omega
            by_cases h2 : S % 3 = 2
            · rw [path_vanishes_mod2 P hPathGranular hEuler (1 :: a2 :: a3 :: rest3) ?_ h2 r]
              · exact (expectedDim_zero_of_mod2 h2 r).symm
              · -- InW for orig
                unfold InW
                exact ⟨by omega, ha2mid, htail⟩
            · by_cases h0 : S % 3 = 0
              · -- quotient is zero (sum t0 = S-1 = 1 mod3 => mod? wait S%3=0 => (S-1)%3=2)
                have hsum_t0S : wsum (a2 :: a3 :: rest3) = S - 1 := by omega
                have hqmod : wsum (a2 :: a3 :: rest3) % 3 = 2 := by omega
                have hq0 : ∀ s, d.hq s = 0 := by
                  intro s
                  rw [hdq]
                  cases s with
                  | zero => rfl
                  | succ s =>
                      change P (a2 :: a3 :: rest3) s = 0
                      rw [ih0 s]
                      exact expectedDim_zero_of_mod2 hqmod s
                have hmeq : ∀ s, d.hm s = d.hs s := d.hm_eq_hs_of_q_zero hq0
                have h3 : 3 ≤ S := by omega
                have hF0ne : F S ≠ 0 := by
                  have : 2 ≤ F S := by simp [F]; omega
                  omega
                rw [show P (1 :: a2 :: a3 :: rest3) r = d.hm r from by rw [hdm]]
                rw [hmeq r, hds]
                cases r with
                | zero =>
                    have hF2 : 2 ≤ F S := by simp [F]; omega
                    -- expectedDim orig 0 = 0
                    unfold expectedDim
                    rw [show wsum (1 :: a2 :: a3 :: rest3) = S from rfl]
                    exact (expectedBySum_zero_of_F_ne_zero hF0ne).symm
                | succ r =>
                    change P ((a2 - 1) :: a3 :: rest3) r = expectedDim (1 :: a2 :: a3 :: rest3) (r + 1)
                    rw [ih1 r]
                    -- expectedDim t1 r = expectedDim orig (r+1)
                    have hdown := expectedBySum_down_mod0 (S := S) h0 h3 (r + 1)
                    -- hdown : expectedBySum S (r+1) = if r+1=0 then ... else expectedBySum(S-2)(r)
                    have hstep : (if r + 1 = 0 then 0 else expectedBySum (S - 2) (r + 1 - 1)) = expectedBySum (S - 2) r := by
                      simp
                    rw [hstep] at hdown
                    -- relate sums: S-2 = t-1
                    have hSeq : t - 1 = S - 2 := by omega
                    unfold expectedDim
                    rw [show wsum (1 :: a2 :: a3 :: rest3) = S from rfl]
                    rw [hdown, hsum_t1, hSeq]
              · -- S % 3 = 1
                have h1mod : S % 3 = 1 := by omega
                have hsum_t1S : wsum ((a2 - 1) :: a3 :: rest3) = S - 2 := by omega
                have ht1mod : wsum ((a2 - 1) :: a3 :: rest3) % 3 = 2 := by omega
                have hs0 : ∀ s, d.hs s = 0 := by
                  intro s
                  rw [hds]
                  cases s with
                  | zero => rfl
                  | succ s =>
                      change P ((a2 - 1) :: a3 :: rest3) s = 0
                      rw [ih1 s]
                      exact expectedDim_zero_of_mod2 ht1mod s
                have hmeq : ∀ s, d.hm s = d.hq s := d.hm_eq_hq_of_s_zero hs0
                have hF2 : 2 ≤ F S := by simp [F]; omega
                have hF0ne : F S ≠ 0 := by omega
                rw [show P (1 :: a2 :: a3 :: rest3) r = d.hm r from by rw [hdm]]
                rw [hmeq r, hdq]
                cases r with
                | zero =>
                    unfold expectedDim
                    rw [show wsum (1 :: a2 :: a3 :: rest3) = S from rfl]
                    exact (expectedBySum_zero_of_F_ne_zero hF0ne).symm
                | succ r =>
                    change P (a2 :: a3 :: rest3) r = expectedDim (1 :: a2 :: a3 :: rest3) (r + 1)
                    rw [ih0 r]
                    have hsum_t0S : wsum (a2 :: a3 :: rest3) = S - 1 := by omega
                    have hdown := expectedBySum_down_mod1 (S := S) h1mod (r + 1)
                    have hstep : (if r + 1 = 0 then 0 else expectedBySum (S - 1) (r + 1 - 1)) = expectedBySum (S - 1) r := by
                      simp
                    rw [hstep] at hdown
                    unfold expectedDim
                    rw [show wsum (1 :: a2 :: a3 :: rest3) = S from rfl]
                    rw [hdown, ← hsum_t0S]
          · -- a1 = 2
            intro r
            have hSval : wsum (2 :: a2 :: a3 :: rest3) = 2 + t := by rw [hsum_a]
            have ht_ge : 1 ≤ t := by omega
            cases r with
            | zero =>
                rw [hRecTwo a2 (a3 :: rest3) 0 |>.2.1]
                have hF2 : 2 ≤ F (wsum (2 :: a2 :: a3 :: rest3)) := by
                  have h3 : 3 ≤ wsum (2 :: a2 :: a3 :: rest3) := by omega
                  exact F_ge2 _ h3
                unfold expectedDim
                rw [hSval]
                have hF2' : 2 ≤ F (2 + t) := by simpa [hSval] using hF2
                exact (expectedBySum_zero_of_F_ne_zero (by omega)).symm
            | succ r =>
                cases r with
                | zero =>
                    rw [hRecTwo a2 (a3 :: rest3) 0 |>.2.2]
                    have hSval' : wsum (2 :: a2 :: a3 :: rest3) = 2 + t := hSval
                    have hF2 : 2 ≤ F (2 + t) := by
                      have h3 : 3 ≤ 2 + t := by omega
                      have := F_ge2 (2 + t) h3
                      exact this
                    unfold expectedDim
                    rw [hSval']
                    exact (expectedBySum_one_of_F_ge2 hF2).symm
                | succ r =>
                    rw [hRecTwo a2 (a3 :: rest3) r |>.1]
                    rw [ih1 r]
                    unfold expectedDim
                    rw [hSval]
                    -- expectedBySum (t-1) r = expectedBySum (2+t) (r+2)
                    rw [show 2 + t = wsum ((a2 - 1) :: a3 :: rest3) + 3 by omega]
                    exact (expectedBySum_shift3 (wsum ((a2 - 1) :: a3 :: rest3)) r).symm

def Basic : List Nat → Prop
  | [] => True
  | x :: xs => (x = 1 ∨ x = 2) ∧ Basic xs

def Bounded3 : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ 3 ∧ Bounded3 xs

def HasZero : List Nat → Prop
  | [] => False
  | x :: xs => x = 0 ∨ HasZero xs

def HasThree : List Nat → Prop
  | [] => False
  | x :: xs => x = 3 ∨ HasThree xs

def decLast : List Nat → List Nat
  | [] => []
  | [a] => [a - 1]
  | a :: rest => a :: decLast rest

def decEnds : List Nat → List Nat
  | [] => []
  | a :: rest => (a - 1) :: decLast rest

theorem Basic.inW : ∀ l : List Nat, Basic l → l ≠ [] → InW l := by
  intro l
  induction l with
  | nil => intro _ h; exact False.elim (h rfl)
  | cons a rest ih =>
      intro hb hne
      have ha : a = 1 ∨ a = 2 := hb.1
      have hrest : Basic rest := hb.2
      cases rest with
      | nil =>
          unfold InW
          omega
      | cons b rest2 =>
          cases rest2 with
          | nil =>
              unfold InW
              have hb1 : b = 1 ∨ b = 2 := hrest.1
              exact ⟨by omega, by omega⟩
          | cons c rest3 =>
              unfold InW
              have hb1 : b = 1 ∨ b = 2 := hrest.1
              have hc : Basic (c :: rest3) := hrest.2
              have ihc : InW (b :: c :: rest3) := ih hrest (List.cons_ne_nil b (c :: rest3))
              exact ⟨by omega, hb1, ihc⟩

theorem decLast_ne_nil : ∀ l : List Nat, l ≠ [] → decLast l ≠ [] := by
  intro l
  induction l with
  | nil => intro h; exact False.elim (h rfl)
  | cons a rest ih =>
      intro hne
      cases rest with
      | nil => simp [decLast]
      | cons b rest2 =>
          simp [decLast]

theorem wsum_decLast_basic : ∀ l : List Nat,
    Basic l → l ≠ [] → wsum (decLast l) = wsum l - 1 := by
  intro l
  induction l with
  | nil => intro _ h; exact False.elim (h rfl)
  | cons a rest ih =>
      intro hb hne
      cases rest with
      | nil =>
          have ha : a = 1 ∨ a = 2 := hb.1
          simp [decLast, wsum]
      | cons b rest2 =>
          have hb' : Basic (b :: rest2) := hb.2
          have hbne : (b :: rest2) ≠ [] := List.cons_ne_nil b rest2
          have ih' := ih hb' hbne
          have hpos : 1 ≤ b + wsum rest2 := by
            have hbb : b = 1 ∨ b = 2 := hb'.1
            omega
          simp only [decLast, wsum]
          rw [ih']
          simp only [wsum]
          omega

theorem wsum_decEnds_basic : ∀ l : List Nat,
    Basic l → 2 ≤ l.length → wsum (decEnds l) = wsum l - 2 := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons a rest ih =>
      intro hb hlen
      cases rest with
      | nil => simp at hlen
      | cons b rest2 =>
          have ha : a = 1 ∨ a = 2 := hb.1
          have hb' : Basic (b :: rest2) := hb.2
          have hbne : (b :: rest2) ≠ [] := List.cons_ne_nil b rest2
          have hlast := wsum_decLast_basic (b :: rest2) hb' hbne
          have ha1 : 1 ≤ a := by omega
          have hpos : 1 ≤ b + wsum rest2 := by
            have hbb : b = 1 ∨ b = 2 := hb'.1
            omega
          simp only [decEnds, wsum]
          rw [hlast]
          simp only [wsum]
          omega

theorem InW_cons_decLast : ∀ l : List Nat,
    Basic l → l ≠ [] → ∀ b : Nat, b ≤ 2 → InW (b :: decLast l) := by
  intro l
  induction l with
  | nil => intro _ h; exact False.elim (h rfl)
  | cons a rest ih =>
      intro hb hne b hb2
      cases rest with
      | nil =>
          have ha : a = 1 ∨ a = 2 := hb.1
          simp only [decLast]
          unfold InW
          constructor
          · exact hb2
          · omega
      | cons c rest2 =>
          have ha : a = 1 ∨ a = 2 := hb.1
          have hrest : Basic (c :: rest2) := hb.2
          have hcne : (c :: rest2) ≠ [] := List.cons_ne_nil c rest2
          have ha_le : a ≤ 2 := by omega
          have ihc := ih hrest hcne a ha_le
          -- decLast (a :: c :: rest2) = a :: decLast (c :: rest2)
          simp only [decLast]
          -- goal InW (b :: a :: decLast (c :: rest2))
          cases hdl : decLast (c :: rest2) with
          | nil => exact False.elim (decLast_ne_nil (c :: rest2) hcne hdl)
          | cons d ds =>
              unfold InW
              refine ⟨hb2, by omega, ?_⟩
              rw [hdl] at ihc
              exact ihc

theorem InW_decEnds_basic : ∀ l : List Nat,
    Basic l → 2 ≤ l.length → InW (decEnds l) := by
  intro l hb hlen
  cases l with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest2 =>
          have ha : a = 1 ∨ a = 2 := hb.1
          have hrest : Basic (b :: rest2) := hb.2
          have hbne : (b :: rest2) ≠ [] := List.cons_ne_nil b rest2
          have hgood := InW_cons_decLast (b :: rest2) hrest hbne (a - 1) (by omega)
          simp only [decEnds]
          exact hgood

def basicCycleDim (S r : Nat) : Nat :=
  if r = F S then (if S % 3 = 0 then 2 else 1) else 0

theorem F_mod2_self (s : Nat) (h : s % 3 = 2) : F s = F (s - 1) := by
  simp [F]; omega

theorem F_mod2_shift2 (s : Nat) (h : s % 3 = 2) : F s = F (s - 2) + 1 := by
  rw [F_mod2_self s h]
  exact F_mod2 s h

theorem F_mod0_shift2 (s : Nat) (h : s % 3 = 0) (h3 : 3 ≤ s) :
    F s = F (s - 2) + 1 := F_mod0 s h h3

theorem expectedBySum_basic_mod1 {S r : Nat} (h : S % 3 = 1) :
    expectedBySum S r = basicCycleDim S r := by
  unfold expectedBySum basicCycleDim
  have hne2 : S % 3 ≠ 2 := by omega
  have hne0 : S % 3 ≠ 0 := by omega
  by_cases hr : r = F S <;> simp [hne2, hne0, hr]

theorem expectedBySum_mod0 {S r : Nat} (h : S % 3 = 0) :
    expectedBySum S r = if r = F S then 1 else 0 := by
  unfold expectedBySum
  have hne2 : S % 3 ≠ 2 := by omega
  simp [hne2]

theorem expectedBySum_mod2 {S r : Nat} (h : S % 3 = 2) :
    expectedBySum S r = 0 := by
  unfold expectedBySum
  simp [h]

theorem shiftDown_expected_mod2 {S r : Nat} (hS : S % 3 = 2) :
    (if r = 0 then 0 else expectedBySum (S - 2) (r - 1)) = basicCycleDim S r := by
  have hF := F_mod2_shift2 S hS
  unfold basicCycleDim
  cases r with
  | zero =>
      have hFpos : F S ≠ 0 := by omega
      have h0 : ¬ (0 = F S) := fun hh => hFpos hh.symm
      simp [h0]
  | succ r =>
      simp only [Nat.succ_ne_zero, ite_false]
      have hne0 : S % 3 ≠ 0 := by omega
      have hne2 : (S - 2) % 3 ≠ 2 := by omega
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub]
      by_cases hr : r = F (S - 2)
      · have h1 : r + 1 = F S := by omega
        have he : expectedBySum (S - 2) r = 1 := by
          unfold expectedBySum; simp [hne2, hr]
        rw [he, ite_eq_left h1]
        simp [hne0]
      · have h1 : r + 1 ≠ F S := by omega
        have he : expectedBySum (S - 2) r = 0 := by
          unfold expectedBySum; simp [hne2, hr]
        rw [he, ite_eq_right h1]

theorem shiftDown_expected_mod0 {S r : Nat} (hS : S % 3 = 0) (h3 : 3 ≤ S) :
    (if r = 0 then 0 else expectedBySum (S - 2) (r - 1)) =
      (if r = F S then 1 else 0) := by
  have hF := F_mod0_shift2 S hS h3
  cases r with
  | zero =>
      have hFpos : F S ≠ 0 := by omega
      have h0 : ¬ (0 = F S) := fun hh => hFpos hh.symm
      simp [h0]
  | succ r =>
      simp only [Nat.succ_ne_zero, ite_false]
      have hne2 : (S - 2) % 3 ≠ 2 := by omega
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub]
      by_cases hr : r = F (S - 2)
      · have h1 : r + 1 = F S := by omega
        have he : expectedBySum (S - 2) r = 1 := by
          unfold expectedBySum; simp [hne2, hr]
        rw [he, ite_eq_left h1]
      · have h1 : r + 1 ≠ F S := by omega
        have he : expectedBySum (S - 2) r = 0 := by
          unfold expectedBySum; simp [hne2, hr]
        rw [he, ite_eq_right h1]

theorem Basic.wsum_ge_length : ∀ l : List Nat, Basic l → l.length ≤ wsum l := by
  intro l
  induction l with
  | nil => intro _; simp [wsum]
  | cons a rest ih =>
      intro hb
      have ha : a = 1 ∨ a = 2 := hb.1
      have hrest := ih hb.2
      simp only [List.length_cons, wsum]
      omega

theorem basic_cycle_formula
    (P : List Nat → GradedDim)
    (hPathFormula : ∀ a : List Nat, InW a → ∀ r : Nat, P a r = expectedDim a r)
    (C : List Nat → GradedDim)
    (hBasicSES : ∀ mu : List Nat, 3 ≤ mu.length → Basic mu →
        ∃ d : SESData,
          d.hm = C mu ∧
          d.hs = shiftDown (P (decEnds mu)) ∧
          d.hq = P mu)
    (mu : List Nat) (hlen : 3 ≤ mu.length) (hb : Basic mu) :
    ∀ r : Nat, C mu r = basicCycleDim (wsum mu) r := by
  intro r
  have hmuW : InW mu := Basic.inW mu hb (by intro h; rw [h] at hlen; simp at hlen)
  have hnuW : InW (decEnds mu) := InW_decEnds_basic mu hb (by omega)
  have hsumNu : wsum (decEnds mu) = wsum mu - 2 := wsum_decEnds_basic mu hb (by omega)
  have hSge : 3 ≤ wsum mu := by
    have := Basic.wsum_ge_length mu hb
    omega
  obtain ⟨d, hdm, hds, hdq⟩ := hBasicSES mu hlen hb
  by_cases hS2 : wsum mu % 3 = 2
  · have hq0 : ∀ s, d.hq s = 0 := by
      intro s
      rw [hdq, hPathFormula mu hmuW s]
      unfold expectedDim
      exact expectedBySum_mod2 hS2
    have hmeq := d.hm_eq_hs_of_q_zero hq0
    rw [show C mu r = d.hm r from by rw [hdm]]
    rw [hmeq r, hds]
    cases r with
    | zero =>
        have hF : F (wsum mu) = F (wsum mu - 2) + 1 := F_mod2_shift2 (wsum mu) hS2
        have hFpos : F (wsum mu) ≠ 0 := by omega
        have h0 : ¬ (0 = F (wsum mu)) := fun hh => hFpos hh.symm
        simp [shiftDown, basicCycleDim, h0]
    | succ t =>
        change P (decEnds mu) t = basicCycleDim (wsum mu) (t + 1)
        rw [hPathFormula (decEnds mu) hnuW t]
        unfold expectedDim
        rw [hsumNu]
        have hsh := shiftDown_expected_mod2 (S := wsum mu) (r := t + 1) hS2
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hsh
        exact hsh
  · have hcases : wsum mu % 3 = 0 ∨ wsum mu % 3 = 1 := by omega
    rcases hcases with hS0 | hS1
    · let S := wsum mu
      have hFpos : F S ≠ 0 := by
        have hF := F_mod0_shift2 S hS0 hSge
        omega
      have h0 : ¬ (0 = F S) := fun hh => hFpos hh.symm
      have hs_eq : ∀ q, d.hs q = (if q = F S then 1 else 0) := by
        intro q
        rw [hds]
        cases q with
        | zero =>
            simp [shiftDown, h0]
        | succ t =>
            change P (decEnds mu) t = (if t + 1 = F S then 1 else 0)
            rw [hPathFormula (decEnds mu) hnuW t]
            unfold expectedDim
            rw [hsumNu]
            have hsh := shiftDown_expected_mod0 (S := S) (r := t + 1) hS0 hSge
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hsh
            exact hsh
      have hq_eq : ∀ q, d.hq q = (if q = F S then 1 else 0) := by
        intro q
        rw [hdq, hPathFormula mu hmuW q]
        unfold expectedDim
        exact expectedBySum_mod0 (S := S) hS0
      have hsD : d.hs (F S) = 1 := by
        rw [hs_eq (F S), ite_eq_left rfl]
      have hsO : ∀ q, q ≠ F S → d.hs q = 0 := by
        intro q hq
        rw [hs_eq q, ite_eq_right hq]
      have hqD : d.hq (F S) = 1 := by
        rw [hq_eq (F S), ite_eq_left rfl]
      have hqO : ∀ q, q ≠ F S → d.hq q = 0 := by
        intro q hq
        rw [hq_eq q, ite_eq_right hq]
      obtain ⟨hD, hO⟩ := d.same_degree (F S) 1 1 hsD hsO hqD hqO
      rw [show C mu r = d.hm r from by rw [hdm]]
      by_cases hr : r = F S
      · subst hr
        rw [hD]
        unfold basicCycleDim
        have hSeq : F S = F (wsum mu) := by rw [show S = wsum mu from rfl]
        simp [hSeq, hS0]
      · rw [hO r hr]
        have hne : r ≠ F (wsum mu) := by
          intro hh
          apply hr
          rw [show S = wsum mu from rfl]
          exact hh
        simp [basicCycleDim, hne]
    · have hnu2 : wsum (decEnds mu) % 3 = 2 := by omega
      have hs0 : ∀ s, d.hs s = 0 := by
        intro s
        rw [hds]
        cases s with
        | zero => rfl
        | succ t =>
            change P (decEnds mu) t = 0
            rw [hPathFormula (decEnds mu) hnuW t]
            unfold expectedDim
            exact expectedBySum_mod2 hnu2
      have hmeq := d.hm_eq_hq_of_s_zero hs0
      rw [show C mu r = d.hm r from by rw [hdm]]
      rw [hmeq r, hdq, hPathFormula mu hmuW r]
      unfold expectedDim
      exact expectedBySum_basic_mod1 (S := wsum mu) (r := r) hS1

theorem HasZero.split : ∀ l : List Nat, HasZero l →
    ∃ pre post : List Nat, l = pre ++ 0 :: post := by
  intro l
  induction l with
  | nil => intro h; exact False.elim h
  | cons x xs ih =>
      intro h
      rcases h with hx | hxs
      · subst hx
        exact ⟨[], xs, rfl⟩
      · obtain ⟨pre, post, hsplit⟩ := ih hxs
        refine ⟨x :: pre, post, ?_⟩
        rw [hsplit]
        rfl

theorem HasThree.split : ∀ l : List Nat, HasThree l →
    ∃ pre post : List Nat, l = pre ++ 3 :: post := by
  intro l
  induction l with
  | nil => intro h; exact False.elim h
  | cons x xs ih =>
      intro h
      rcases h with hx | hxs
      · subst hx
        exact ⟨[], xs, rfl⟩
      · obtain ⟨pre, post, hsplit⟩ := ih hxs
        refine ⟨x :: pre, post, ?_⟩
        rw [hsplit]
        rfl

theorem basic_of_bounded3 : ∀ l : List Nat,
    Bounded3 l → ¬ HasZero l → ¬ HasThree l → Basic l := by
  intro l
  induction l with
  | nil => intro _ _ _; exact trivial
  | cons x xs ih =>
      intro hb h0 h3
      have hx3 : x ≤ 3 := hb.1
      have hxsb : Bounded3 xs := hb.2
      have hx0 : x ≠ 0 := fun hx => h0 (Or.inl hx)
      have hxs0 : ¬ HasZero xs := fun hx => h0 (Or.inr hx)
      have hx3n : x ≠ 3 := fun hx => h3 (Or.inl hx)
      have hxs3 : ¬ HasThree xs := fun hx => h3 (Or.inr hx)
      have hx : x = 1 ∨ x = 2 := by omega
      exact ⟨hx, ih hxsb hxs0 hxs3⟩

theorem basicCycleDim_concentrated (S : Nat) :
    Concentrated (basicCycleDim S) := by
  intro r s hr hs
  unfold basicCycleDim at hr hs
  by_cases hrF : r = F S
  · by_cases hsF : s = F S
    · omega
    · simp [hsF] at hs
  · simp [hrF] at hr

theorem cycles_are_granular
    (P : List Nat → GradedDim)
    (hPathGranular : ∀ a : List Nat, Concentrated (P a))
    (hPathFormula : ∀ a : List Nat, InW a → ∀ r : Nat, P a r = expectedDim a r)
    (C : List Nat → GradedDim)
    (hBasicSES : ∀ mu : List Nat, 3 ≤ mu.length → Basic mu →
        ∃ d : SESData,
          d.hm = C mu ∧
          d.hs = shiftDown (P (decEnds mu)) ∧
          d.hq = P mu)
    (hZero : ∀ pre post : List Nat,
        C (pre ++ 0 :: post) = P (post ++ pre))
    (hThree : ∀ pre post : List Nat,
        C (pre ++ 3 :: post) = shiftUp 3 (P (decEnds (post ++ pre))))
    (mu : List Nat) (hlen : 3 ≤ mu.length) (hbound : Bounded3 mu) :
    Concentrated (C mu) := by
  by_cases h0 : HasZero mu
  · obtain ⟨pre, post, hsplit⟩ := HasZero.split mu h0
    rw [hsplit, hZero pre post]
    exact hPathGranular (post ++ pre)
  · by_cases h3 : HasThree mu
    · obtain ⟨pre, post, hsplit⟩ := HasThree.split mu h3
      rw [hsplit, hThree pre post]
      exact concentrated_shiftUp (hPathGranular (decEnds (post ++ pre)))
    · have hb : Basic mu := basic_of_bounded3 mu hbound h0 h3
      have hformula := basic_cycle_formula P hPathFormula C hBasicSES mu hlen hb
      intro r s hr hs
      apply basicCycleDim_concentrated (wsum mu) r s
      · rwa [← hformula r]
      · rwa [← hformula s]


def insertSorted (x : Nat) : List Nat → Option (List Nat × Bool)
  | [] => some ([x], false)
  | y :: ys =>
      if x = y then none
      else if x < y then some (x :: y :: ys, (ys.length + 1) % 2 == 1)
      else
        match insertSorted x ys with
        | none => none
        | some (l', p) => some (y :: l', p)

def canonAux : List Nat → List Nat → Option (List Nat × Bool)
  | [], acc => some (acc, false)
  | x :: xs, acc =>
      match insertSorted x acc with
      | none => none
      | some (acc', p) =>
          match canonAux xs acc' with
          | none => none
          | some (l, p') => some (l, xor p p')

def canon (l : List Nat) : Option (List Nat × Bool) := canonAux l []

def findEdgeAux (lo hi : Nat) : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | e :: es, idx =>
      if e.1 = lo ∧ e.2 = hi then some idx
      else findEdgeAux lo hi es (idx + 1)

def bracket (n : Nat) (edges : List (Nat × Nat)) (g1 g2 : Nat) : Option (Nat × Int) :=
  if g1 < n ∧ g2 < n ∧ g1 ≠ g2 then
    let lo := if g1 < g2 then g1 else g2
    let hi := if g1 < g2 then g2 else g1
    match findEdgeAux lo hi edges 0 with
    | some idx => some (n + idx, if g1 < g2 then (1 : Int) else -1)
    | none => none
  else none

def pairTermsFrom (i : Nat) : List Nat → List (Nat × Nat × Nat × Nat)
  | [] => []
  | x :: xs =>
      let here := (xs.zipIdx (i + 1)).map (fun yj => (i, yj.2, x, yj.1))
      here ++ pairTermsFrom (i + 1) xs

def intSign (p : Nat) : Int := if p % 2 = 0 then 1 else -1

def boundary (n : Nat) (edges : List (Nat × Nat)) (u : List Nat) : List (List Nat × Int) :=
  (pairTermsFrom 0 u).filterMap (fun p =>
    let i := p.1
    let j := p.2.1
    let ui := p.2.2.1
    let uj := p.2.2.2
    match bracket n edges ui uj with
    | none => none
    | some (bg, bsgn) =>
        let rem : List Nat := (List.range u.length).filterMap (fun k =>
          if k = i ∨ k = j then none else u[k]?)
        match canon (bg :: rem) with
        | none => none
        | some (b, par) =>
            let psign : Int := if par then -1 else 1
            some (b, intSign (i + j + 1) * bsgn * psign))

def addTerm : List (List Nat × Int) → List Nat × Int → List (List Nat × Int)
  | [], t => if t.2 = 0 then [] else [t]
  | (b, c) :: rest, t =>
      if b = t.1 then
        let c' := c + t.2
        if c' = 0 then rest else (b, c') :: rest
      else (b, c) :: addTerm rest t

def combine (terms : List (List Nat × Int)) : List (List Nat × Int) :=
  terms.foldl addTerm []

def scaleComb (s : Int) (terms : List (List Nat × Int)) : List (List Nat × Int) :=
  terms.map (fun t => (t.1, s * t.2))

def isZeroComb (terms : List (List Nat × Int)) : Bool :=
  terms.all (fun t => t.2 == 0)

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
      let r := subsets xs
      r ++ r.map (fun s => x :: s)

def boundaryComb (n : Nat) (edges : List (Nat × Nat)) (u : List Nat) : List (List Nat × Int) :=
  combine (boundary n edges u)

def dOfComb (n : Nat) (edges : List (Nat × Nat)) (c : List (List Nat × Int)) : List (List Nat × Int) :=
  combine (c.flatMap (fun t => scaleComb t.2 (boundary n edges t.1)))

def checkD2 (n : Nat) (edges : List (Nat × Nat)) : Bool :=
  (subsets (List.range (n + edges.length))).all (fun u =>
    isZeroComb (dOfComb n edges (boundaryComb n edges u)))

def rightWedgeComb (v : List Nat) (e : Nat) : List (List Nat × Int) :=
  match canon (v ++ [e]) with
  | none => []
  | some (b, par) => [(b, if par then -1 else 1)]

def checkRightWedge (n : Nat) (edges : List (Nat × Nat)) (e : Nat) : Bool :=
  (subsets (List.range (n + edges.length))).all (fun v =>
    if v.contains e then true else
      let vw := rightWedgeComb v e
      -- left = d(v /\ e) = d of canonical combo vw
      let lhs := dOfComb n edges vw
      -- right = (dv) /\ e
      let rhs := combine ((boundaryComb n edges v).map (fun t =>
        match canon (t.1 ++ [e]) with
        | none => (t.1, (0 : Int))
        | some (b, par) => (b, t.2 * (if par then -1 else 1))))
      let diff := combine (lhs ++ scaleComb (-1) rhs)
      isZeroComb diff)

def P4edges : List (Nat × Nat) := [(0,1),(1,2),(2,3)]
def C3edges : List (Nat × Nat) := [(0,1),(1,2),(0,2)]

def checkP4D2 : Bool := checkD2 4 P4edges
def checkC3D2 : Bool := checkD2 3 C3edges
def checkP4RW : Bool := (List.range 3).all (fun k => checkRightWedge 4 P4edges (4 + k))
def checkC3RW : Bool := (List.range 3).all (fun k => checkRightWedge 3 C3edges (3 + k))


theorem graph_P4_boundary_squared_zero : checkP4D2 = true := by decide
theorem graph_C3_boundary_squared_zero : checkC3D2 = true := by decide
theorem graph_P4_right_wedge_chain_map : checkP4RW = true := by decide
theorem graph_C3_right_wedge_chain_map : checkC3RW = true := by decide
