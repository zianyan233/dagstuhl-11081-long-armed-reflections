import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Yuanhongde Wang. Kucherov's question, Dagstuhl 11081, Section 5.3.
   The three parameters are the start, arm length and gap length.
   We use natural indices from zero, and a half-open word domain. -/
namespace Arm
open Finset

structure Hit where
  a : ℕ
  m : ℕ
  g : ℕ
  deriving DecidableEq

def Hit.code (h : Hit) := 2*(h.a+h.m) + h.g
def Hit.front (h : Hit) (x : ℕ) : Prop := h.a ≤ x ∧ 2*x < 2*h.a + h.m
instance (h : Hit) (x : ℕ) : Decidable (h.front x) := by
  unfold Hit.front
  infer_instance

variable {n : ℕ} {A : Type*} {v : Fin n → A} {p q r : Hit} {x : ℕ}

def letter (v : Fin n → A) (j : ℕ) : Option A :=
  if hj : j < n then some (v ⟨j,hj⟩) else none

/-- Boundary tests before filtering away the two ordinary gap sizes. -/
structure Valid (v : Fin n → A) (h : Hit) : Prop where
  positive : 0 < h.m
  fits : h.a + 2*h.m + h.g ≤ n
  ratio : h.g ≤ h.m
  mirror : ∀ j, h.a ≤ j → j < h.a+h.m →
    letter v j = letter v (h.code - 1 - j)
  inner : 2 ≤ h.g → letter v (h.a+h.m) ≠ letter v (h.a+h.m+h.g-1)
  outer : 0 < h.a → h.a+2*h.m+h.g < n →
    letter v (h.a-1) ≠ letter v (h.a+2*h.m+h.g)

theorem inBounds (h : Valid v p) :
    (∀ j, p.a ≤ j → j < p.a+p.m →
      j < n ∧ j < p.code ∧ p.code - 1 - j < n) ∧
    (2 ≤ p.g → p.a+p.m < n ∧ p.a+p.m+p.g-1 < n) ∧
    (0 < p.a → p.a+2*p.m+p.g < n → p.a-1 < n) := by
  have := h.fits
  unfold Hit.code
  refine ⟨?_,?_,?_⟩ <;> intros <;> omega

noncomputable def allHits (v : Fin n → A) : Finset Hit := by
  classical
  let I := range (n+1)
  exact ((I ×ˢ I ×ˢ I).image fun t => Hit.mk t.1 t.2.1 t.2.2).filter (Valid v)

noncomputable def outputs (v : Fin n → A) :=
  (allHits v).filter fun h => 2 ≤ h.g

theorem mem_allHits : p ∈ allHits v ↔ Valid v p := by
  classical
  unfold allHits
  simp only [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  refine mem_image.mpr ⟨(p.a,p.m,p.g),?_,rfl⟩
  have := h.fits
  simp only [mem_product, mem_range]
  omega

theorem mem_outputs : p ∈ outputs v ↔ Valid v p ∧ 2 ≤ p.g := by
  rw [outputs, mem_filter, mem_allHits]

lemma leftStop (hp : Valid v p) (hq : Valid v q) (e : p.code = q.code)
    (over : p.a < q.a+q.m) : p.a ≤ q.a := by
  by_contra! bad
  have f := hq.fits
  have eq := hq.mirror (p.a-1) (by omega) (by omega)
  unfold Hit.code at e eq
  rw [show 2*(q.a+q.m)+q.g-1-(p.a-1) = p.a+2*p.m+p.g by omega] at eq
  exact hp.outer (by omega) (by omega) eq

lemma uniqueAtEnd (hp : Valid v p) (hq : Valid v q) (e : p.code = q.code)
    (b : p.a+p.m = q.a+q.m) : p = q := by
  have := hp.positive
  have := hq.positive
  have l := leftStop hp hq e (by omega)
  have u := leftStop hq hp e.symm (by omega)
  unfold Hit.code at e
  cases p; cases q
  simp only [Hit.mk.injEq] at *
  omega

def AtFront (v : Fin n → A) (x : ℕ) (h : Hit) :=
  h ∈ outputs v ∧ h.front x

lemma rightStop (hp : AtFront v x p) (hq : AtFront v x q) (e : p.code = q.code) :
    q.a+q.m ≤ p.a+p.m := by
  obtain ⟨vp,g⟩ := mem_outputs.mp hp.1
  obtain ⟨left,right⟩ := hp.2
  have u := hq.2.1
  by_contra! bad
  have eq := (mem_outputs.mp hq.1).1.mirror (p.a+p.m) (by omega) bad
  rw [← e, show p.code-1-(p.a+p.m) = p.a+p.m+p.g-1 by unfold Hit.code; omega] at eq
  exact vp.inner g eq

theorem uniqueCode (hp : AtFront v x p) (hq : AtFront v x q) (e : p.code = q.code) :
    p = q :=
  uniqueAtEnd (mem_outputs.mp hp.1).1 (mem_outputs.mp hq.1).1 e
    (le_antisymm (rightStop hq hp e.symm) (rightStop hp hq e))

/-- On the common part of two left arms a difference of codes is a shift. -/
lemma translate (hq : AtFront v x q) (hr : AtFront v x r) {d t j : ℕ}
    (cd : q.code+d = r.code) (l : 2*t ≤ q.m) (u : 2*t ≤ r.m)
    (lo : x ≤ j) (hi : j+d < x+t) : letter v j = letter v (j+d) := by
  obtain ⟨a,b⟩ := hq.2
  obtain ⟨c,e⟩ := hr.2
  have s := (mem_outputs.mp hq.1).1.mirror j (by omega) (by omega)
  have z := (mem_outputs.mp hr.1).1.mirror (j+d) (by omega) (by omega)
  rw [show r.code-1-(j+d) = q.code-1-j by omega] at z
  exact s.trans z.symm

theorem separate (hp : AtFront v x p) (hq : AtFront v x q) (hr : AtFront v x r)
    (l : 6*p.m ≤ q.m) (u : 6*p.m ≤ r.m) (lt : q.code < r.code) :
    p.m < 2*(r.code-q.code) := by
  by_contra! bad
  obtain ⟨h,g⟩ := mem_outputs.mp hp.1
  have small := h.ratio
  obtain ⟨a,b⟩ := hp.2
  let d := r.code-q.code
  let B := p.a+p.m
  let Y := B+p.g-1
  have sh := fun j => translate (t := 3*p.m) (j := j) (d := d) hq hr
    (by omega) (by omega) (by omega)
  have first := sh (B-d) (by omega) (by omega)
  have last := sh Y (by omega) (by omega)
  have cross := h.mirror (B-d) (by omega) (by omega)
  rw [show B-d+d = B by omega] at first
  rw [show p.code-1-(B-d) = Y+d by unfold Hit.code; omega] at cross
  exact h.inner g (first.symm.trans (cross.trans last.symm))

def Spaced (T : Finset Hit) (s : ℕ) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p.code < q.code → 4*p.code+s ≤ 4*q.code

/-- Disjoint integer intervals attached to codes. -/
theorem pack {T : Finset Hit} {s m : ℕ}
    (hs : s ≤ m) (occ : ∀ p ∈ T, AtFront v x p)
    (size : ∀ p ∈ T, p.m < 6*m) (dist : Spaced T s) :
    T.card * s ≤ 73*m := by
  let f := fun e : Hit × ℕ => 4*e.1.code+e.2-8*x
  have loc (p : Hit) (hp : p ∈ T) : 2*x ≤ p.code ∧ p.code < 2*x+18*m := by
    have h := occ p hp
    have le := (mem_outputs.mp h.1).1.ratio
    have l := size p hp
    obtain ⟨i,j⟩ := h.2
    unfold Hit.code
    omega
  have inj : (T ×ˢ range s).card ≤ (range (73*m)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨p,j⟩ he
      simp only [mem_coe, mem_product, mem_range] at he
      have b := loc p he.1
      change 4*p.code+j-8*x ∈ range (73*m)
      exact mem_range.mpr (by omega)
    · rintro ⟨p,j⟩ he ⟨q,k⟩ hf eq
      simp only [mem_coe, mem_product, mem_range] at he hf
      change 4*p.code+j-8*x = 4*q.code+k-8*x at eq
      have a := loc p he.1
      have b := loc q hf.1
      have e : p.code = q.code := by
        rcases lt_trichotomy p.code q.code with h|h|h
        · have := dist p he.1 q hf.1 h; omega
        · exact h
        · have := dist q hf.1 p he.1 h; omega
      exact Prod.ext (uniqueCode (occ p he.1) (occ q hf.1) e) (show j = k by omega)
  simpa using inj

def fee (p : Hit) : ℚ := 1 / (p.m : ℚ)

lemma block {T : Finset Hit} {s m : ℕ}
    (pos : 0 < s) (hs : s ≤ m) (h : T.card * s ≤ 73*m)
    (len : ∀ p ∈ T, m ≤ p.m) : ∑ p ∈ T, fee p ≤ 73 / (s : ℚ) := by
  have a : (0:ℚ) < m := by exact_mod_cast pos.trans_le hs
  have b : (0:ℚ) < s := by exact_mod_cast pos
  calc
    _ ≤ ∑ _p ∈ T, 1 / (m:ℚ) := sum_le_sum fun p hp =>
      one_div_le_one_div_of_le a (by exact_mod_cast len p hp)
    _ = (T.card:ℚ)/m := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := (div_le_div_iff₀ a b).mpr (by exact_mod_cast h)

/-- Induct on the subfamily, not on the number of dyadic scales. -/
theorem harmonic (T : Finset Hit) (s : ℕ) (pos : 0 < s)
    (occ : ∀ p ∈ T, AtFront v x p) (len : ∀ p ∈ T, s ≤ p.m)
    (dist : Spaced T s) : ∑ p ∈ T, fee p ≤ 146 / (s : ℚ) := by
  induction T using Finset.strongInductionOn generalizing s with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · obtain ⟨p,hp,minimal⟩ := exists_min_image T Hit.m ne
      have lo := len p hp
      let cut := fun q : Hit => q.m < 6*p.m
      let L := T.filter cut
      let R := T.filter (fun q => ¬ cut q)
      have subL : L ⊆ T := filter_subset _ _
      have subR : R ⊂ T := by
        refine ⟨filter_subset _ _,fun incl => ?_⟩
        have h := (mem_filter.mp (incl hp)).2
        unfold cut at h
        omega
      have left : ∑ q ∈ L, fee q ≤ 73/(s:ℚ) := by
        refine block pos lo ?_ (fun q hq => minimal q (subL hq))
        exact pack lo (fun q hq => occ q (subL hq))
          (fun _ hq => (mem_filter.mp hq).2)
          (fun q hq r hr => dist q (subL hq) r (subL hr))
      have big (q : Hit) (hq : q ∈ R) : 6*p.m ≤ q.m :=
        le_of_not_gt (mem_filter.mp hq).2
      have rem (q : Hit) (hq : q ∈ R) := occ q (subR.1 hq)
      have right : ∑ q ∈ R, fee q ≤ 146 / ((2*s:ℕ):ℚ) := by
        apply ih R subR (2*s) (by omega) rem
        · intro q hq; have := big q hq; omega
        · intro q hq r hr lt
          have := separate (occ p hp) (rem q hq) (rem r hr) (big q hq) (big r hr) lt
          omega
      rw [← sum_filter_add_sum_filter_not T cut fee]
      refine (add_le_add left right).trans (le_of_eq ?_)
      push_cast
      ring
    · rw [not_nonempty_iff_eq_empty.mp ne, sum_empty]
      exact div_nonneg (by norm_num) (by exact_mod_cast pos.le)

theorem localBound (v : Fin n → A) (x : ℕ) (S : Finset Hit) (sub : S ⊆ outputs v) :
    (∑ p ∈ S, if p.front x then fee p else 0) ≤ 146 := by
  let T := S.filter fun p => p.front x
  have occ (p : Hit) (hp : p ∈ T) : AtFront v x p := by
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact ⟨sub a,b⟩
  have h := harmonic T 1 (by decide) occ (fun p hp => (mem_outputs.mp (occ p hp).1).1.positive)
    (by intro p _ q _ e; omega)
  rw [← sum_filter]
  simpa using h

theorem prices (v : Fin n → A) (z : ℕ → ℚ) (hz : ∀ x < n, 0 ≤ z x) :
    (∑ p ∈ outputs v, ∑ x ∈ range n, if p.front x then z x * fee p else 0) ≤
    146 * ∑ x ∈ range n, z x := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := localBound v i (outputs v) (by exact fun _ e => e)
  rw [← sum_filter, ← mul_sum, mul_comm 146]
  rw [← sum_filter] at h
  exact mul_le_mul_of_nonneg_left h (hz i (mem_range.mp hi))

/-- This is the actual neighbourhood condition for Hall's theorem.
    D need not be an interval or even a subset of the word. -/
theorem neighborhood (v : Fin n → A) (S : Finset Hit) (D : Finset ℕ)
    (sub : S ⊆ outputs v) (covers : ∀ p ∈ S, ∀ i, p.front i → i ∈ D) :
    S.card ≤ 292 * D.card := by
  have one (p : Hit) (hp : p ∈ S) :
      (1:ℚ)/2 ≤ ∑ i ∈ D, if p.front i then fee p else 0 := by
    let U := D.filter p.front
    have sz : (p.m+1)/2 ≤ U.card := by
      rw [← card_range ((p.m+1)/2)]
      apply card_le_card_of_injOn (fun i => p.a+i)
      · intro i hi
        have l := mem_range.mp hi
        have f : p.front (p.a+i) := by unfold Hit.front; omega
        exact mem_filter.mpr ⟨covers p hp _ f,f⟩
      · intro i _ j _ e
        exact Nat.add_left_cancel e
    have pos : (0:ℚ) < p.m := by exact_mod_cast (mem_outputs.mp (sub hp)).1.positive
    have h : 1*p.m ≤ U.card*2 := by omega
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change 1/(2:ℚ) ≤ (U.card:ℚ) * (1/(p.m:ℚ))
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by norm_num) pos).mpr (by exact_mod_cast h)
  have h : (S.card:ℚ)/2 ≤ (D.card:ℚ)*146 := by
    calc
      _ = ∑ _p ∈ S, (1:ℚ)/2 := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ S, ∑ i ∈ D, if p.front i then fee p else 0 := sum_le_sum one
      _ = ∑ i ∈ D, ∑ p ∈ S, if p.front i then fee p else 0 := sum_comm
      _ ≤ ∑ _i ∈ D, (146:ℚ) := sum_le_sum fun i _ => localBound v i S sub
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have e : (S.card:ℚ) ≤ 292 * D.card :=
    ((div_le_iff₀ (by norm_num : (0:ℚ) < 2)).mp h).trans (le_of_eq (by ring))
  exact_mod_cast e

theorem question53 (v : Fin n → A) : (outputs v).card ≤ 292*n := by
  have h := neighborhood v (outputs v) (range n) (by exact fun _ e => e) (by
    intro p hp i hi
    have := (mem_outputs.mp hp).1.fits
    unfold Hit.front at hi
    exact mem_range.mpr (by omega))
  simpa using h

theorem smallGaps (v : Fin n → A) :
    ((allHits v).filter fun p => ¬ 2 ≤ p.g).card ≤ 2*n := by
  rw [← card_range (2*n)]
  apply card_le_card_of_injOn (fun p => p.code-2)
  · intro p hp
    obtain ⟨h,b⟩ := mem_filter.mp hp
    have a := (mem_allHits.mp h).positive
    have z := (mem_allHits.mp h).fits
    apply mem_range.mpr
    change p.code-2 < 2*n
    unfold Hit.code
    omega
  · intro p hp q hq e
    obtain ⟨h,b⟩ := mem_filter.mp hp
    obtain ⟨k,d⟩ := mem_filter.mp hq
    have a := (mem_allHits.mp h).positive
    have c := (mem_allHits.mp k).positive
    change p.code-2 = q.code-2 at e
    unfold Hit.code at e
    exact uniqueAtEnd (mem_allHits.mp h) (mem_allHits.mp k)
      (by unfold Hit.code; omega) (by omega)

theorem withOrdinary (v : Fin n → A) : (allHits v).card ≤ 294*n := by
  have a := question53 v
  have b := smallGaps v
  unfold outputs at a
  rw [← card_filter_add_card_filter_not (s := allHits v) (fun p => 2 ≤ p.g)]
  omega

end Arm
#check Arm.mem_outputs
#check Arm.question53
#check Arm.withOrdinary
#print axioms Arm.inBounds
#print axioms Arm.mem_allHits
#print axioms Arm.mem_outputs
#print axioms Arm.uniqueCode
#print axioms Arm.translate
#print axioms Arm.separate
#print axioms Arm.pack
#print axioms Arm.harmonic
#print axioms Arm.localBound
#print axioms Arm.prices
#print axioms Arm.neighborhood
#print axioms Arm.question53
#print axioms Arm.smallGaps
#print axioms Arm.withOrdinary
