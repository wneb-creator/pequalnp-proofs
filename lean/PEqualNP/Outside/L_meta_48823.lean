import PEqualNP.Defs
import Mathlib.Tactic.IntervalCases

-- The generic canonical live-wire checker and circuit bridge are copied from merged
-- L_meta_48813 in this repository, under Apache-2.0. The recursive certificates below
-- are newly generated for the posted six-input function.

namespace PEqualNP.Outside.L_meta_48823

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h


theorem knownCloses_true_iff (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownCloses target bounds state = true ↔ ∃ b ∈ bounds, boundCloses target state b = true := by
  induction bounds with
  | nil => simp [knownCloses]
  | cons b bs ih =>
    change (boundCloses target state b || knownCloses target bs state) = true ↔ _
    simp only [Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (hb | ⟨c, hc, hclose⟩)
      · exact ⟨b, Or.inl rfl, hb⟩
      · exact ⟨c, Or.inr hc, hclose⟩
    · rintro ⟨c, rfl | hc, hclose⟩
      · exact Or.inl hclose
      · exact Or.inr ⟨c, hc, hclose⟩

theorem knownCloses_mono {target : Nat} {small large : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (sub : ∀ b ∈ small, b ∈ large) (h : knownCloses target small state = true) :
    knownCloses target large state = true := by
  obtain ⟨b, hb, hc⟩ := (knownCloses_true_iff target small state).mp h
  exact (knownCloses_true_iff target large state).mpr ⟨b, sub b hb, hc⟩

theorem dagLocal_mono {mask goal : Nat} {small large : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (sub : ∀ b ∈ small, b ∈ large) (h : dagLocal mask goal small state = true) :
    dagLocal mask goal large state = true := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocal at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (knownCloses_mono sub h)

theorem treeBlock_all_true {lo hi : Nat} {f : Nat → Bool}
    (h : ∀ i, lo ≤ i → i < hi → f i = true) : treeBlock lo hi f = true := by
  unfold treeBlock
  suffices ∀ steps a b, (∀ i, a ≤ i → i < b → f i = true) →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true from this (hi - lo + 1) lo hi h
  intro steps
  induction steps with
  | zero => intro a b h; rfl
  | succ s ih =>
    intro a b h
    dsimp only
    by_cases hab : a < b
    · have hb : Nat.blt a b = true := Nat.blt_eq.mpr hab
      simp only [hb, ite_true]
      set m := (a + b) / 2
      by_cases ham : a = m
      · have he : Nat.beq a m = true := Nat.beq_eq.mpr ham
        simp only [he, ite_true]
        exact h a (Nat.le_refl _) hab
      · have he : Nat.beq a m = false := beq_false_ne ham
        simp only [he, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        constructor
        · exact ih a m (fun i hi1 hi2 => h i hi1 (by omega))
        · exact ih m b (fun i hi1 hi2 => h i (by omega) hi2)
    · have hb : Nat.blt a b = false := by
        cases e : Nat.blt a b
        · rfl
        · exact absurd (Nat.blt_eq.mp e) hab
      simp only [hb, Bool.false_eq_true, ite_false]

theorem treeBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (hf : treeBlock lo hi f = true) (mono : ∀ i, f i = true → g i = true) :
    treeBlock lo hi g = true := by
  apply treeBlock_all_true
  intro i hi1 hi2
  exact mono i (treeBlock_at hf hi1 hi2)

theorem dagCheckChildren_mono {mask goal : Nat}
    {small large : List (Nat × List Nat × Nat × Nat)}
    {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (sub : ∀ b ∈ small, b ∈ large)
    (h : dagCheckChildren mask goal small ref state = true) :
    dagCheckChildren mask goal large ref state = true := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildren at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with hz | ⟨hn, ht⟩
  · exact Or.inl hz
  · refine Or.inr ⟨hn, ?_⟩
    apply treeBlock_mono ht
    intro a ha
    apply treeBlock_mono ha
    intro b hb
    apply treeBlock_mono hb
    intro op ho
    simp only [forceW_eq, Bool.or_eq_true] at ho ⊢
    rcases ho with hs | hs
    · exact Or.inl hs
    · apply Or.inr
      apply treeBlock_mono hs
      intro keep hk
      simp only [forceWs_eq, Bool.or_eq_true] at hk ⊢
      rcases hk with hwide | hlocal | href
      · exact Or.inl hwide
      · exact Or.inr (Or.inl (dagLocal_mono sub hlocal))
      · exact Or.inr (Or.inr href)

theorem dagCheckNode_mono {mask goal count : Nat}
    {small large : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {links : Nat → Nat → Option Nat} {i : Nat}
    (sub : ∀ b ∈ small, b ∈ large)
    (h : dagCheckNode mask goal small count states links i = true) :
    dagCheckNode mask goal large count states links i = true := by
  unfold dagCheckNode at h ⊢
  cases hs : states i with
  | none => simp only [hs] at h; contradiction
  | some state =>
    simp only [hs] at h ⊢
    exact dagCheckChildren_mono sub h

theorem dagCheckNodeF_mono {mask goal count : Nat}
    {small large : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {links : Nat → Nat → Option Nat} {i : Nat}
    (hgoals : ∀ b ∈ large, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (sub : ∀ b ∈ small, b ∈ large)
    (h : dagCheckNodeF mask goal small count states links i = true) :
    dagCheckNodeF mask goal large count states links i = true := by
  have hsmall : ∀ b ∈ small, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 :=
    fun b hb => hgoals b (sub b hb)
  rw [dagCheckNodeF_eq hsmall] at h
  rw [dagCheckNodeF_eq hgoals]
  exact dagCheckNode_mono sub h

def hintBounds (bounds : List (Nat × List Nat × Nat × Nat)) (bits : Nat) :
    List (Nat × List Nat × Nat × Nat) :=
  match bounds with
  | [] => []
  | b :: bs =>
    if Nat.beq (bits &&& 1) 1 then b :: hintBounds bs (bits >>> 1)
    else hintBounds bs (bits >>> 1)

theorem hintBounds_subset (bounds : List (Nat × List Nat × Nat × Nat)) (bits : Nat) :
    ∀ b ∈ hintBounds bounds bits, b ∈ bounds := by
  induction bounds generalizing bits with
  | nil => simp [hintBounds]
  | cons c cs ih =>
    intro b hb
    simp only [hintBounds] at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ b hb)
    · exact List.mem_cons_of_mem _ (ih _ b hb)

theorem dagCheckNodeF_hints {mask goal count : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {links : Nat → Nat → Option Nat} {i bits : Nat}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (h : dagCheckNodeF mask goal (hintBounds bounds bits) count states links i = true) :
    dagCheckNodeF mask goal bounds count states links i = true :=
  dagCheckNodeF_mono hgoals (hintBounds_subset bounds bits) h

theorem kb0 : KnownBin [] := by
  intro b hb
  cases hb

theorem kb1 {b : Nat × List Nat × Nat × Nat} {bs : List (Nat × List Nat × Nat × Nat)}
    (head : LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1) (tail : KnownBin bs) :
    KnownBin (b :: bs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact head
  · exact tail x hx


def pull (p : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, w => Nat.bit (w.testBit (p 0)) (pull (fun i => p (i + 1)) n w)

theorem pull_testBit (p : Nat → Nat) (n w i : Nat) :
    (pull p n w).testBit i = (decide (i < n) && w.testBit (p i)) := by
  induction n generalizing p i with
  | zero => simp [pull]
  | succ n ih =>
    cases i with
    | zero => cases h : w.testBit (p 0) <;> simp [pull, Nat.bit, h]
    | succ i => simpa [pull, Nat.testBit_bit_succ] using ih (fun j => p (j + 1)) i

theorem pull_zero (p : Nat → Nat) (n : Nat) : pull p n 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [pull_testBit]

theorem pull_and (p : Nat → Nat) (n a b : Nat) :
    pull p n (a &&& b) = pull p n a &&& pull p n b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pull_testBit, Nat.testBit_and]
  cases decide (i < n) <;> simp

theorem pull_or (p : Nat → Nat) (n a b : Nat) :
    pull p n (a ||| b) = pull p n a ||| pull p n b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pull_testBit, Nat.testBit_or]
  cases decide (i < n) <;> simp

theorem pull_xor (p : Nat → Nat) (n a b : Nat) :
    pull p n (a ^^^ b) = pull p n a ^^^ pull p n b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pull_testBit, Nat.testBit_xor]
  cases decide (i < n) <;> simp

theorem canon_pull_canon (p : Nat → Nat) (n mask w : Nat) :
    canon (pull p n mask) (pull p n (canon mask w)) =
      canon (pull p n mask) (pull p n w) := by
  rcases canon_cases mask w with ⟨h0, hw | hw⟩ | ⟨_, hw | hw⟩
  · rw [h0, pull_zero, canon_zero]
    have h := congrArg (pull p n) hw
    rw [pull_and, pull_zero] at h
    rw [← canon_land, h, canon_zero]
  · rw [h0, pull_zero, canon_zero]
    have h := congrArg (pull p n) hw
    rw [pull_and] at h
    rw [← canon_land, h, canon_self]
  · rw [hw, pull_and, canon_land]
  · rw [hw, pull_xor, pull_and, canon_xor_mask, canon_land]

theorem canon_pull_binOp (p : Nat → Nat) (n mask op a b : Nat) :
    let cut := pull p n mask
    let f := fun w => canon cut (pull p n w)
    f (binOp mask op a b) = 0 ∨
    f (binOp mask op a b) = f a ∨
    f (binOp mask op a b) = f b ∨
    ∃ op' < 4, f (binOp mask op a b) = binOp cut op' (f a) (f b) := by
  dsimp only
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨
      binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨
      binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, canon_pull_canon]
  · rw [pull_and]
    exact canon_and_in_binOp _ _ _
  · rw [pull_or]
    exact canon_or_in_binOp _ _ _
  · rw [pull_and, pull_xor]
    have h := canon_and_in_binOp (pull p n mask) (pull p n a)
      (pull p n mask ^^^ pull p n b)
    rwa [canon_xor_mask] at h
  · rw [pull_and, pull_xor]
    have h := canon_and_in_binOp (pull p n mask) (pull p n mask ^^^ pull p n a)
      (pull p n b)
    rwa [canon_xor_mask] at h


theorem avail_map_transport {f : Nat → Nat} (hzero : f 0 = 0)
    {bank : List Nat} {w : Nat} (h : Avail bank w) : Avail (bank.map f) (f w) := by
  rcases h with rfl | h
  · exact Or.inl hzero
  · exact Or.inr (List.mem_map.mpr ⟨w, h, rfl⟩)

theorem gate_map_transport {m₁ m₂ : Nat} {f : Nat → Nat}
    (hzero : f 0 = 0) (hcanon : ∀ w, canon m₂ (f w) = f w)
    (hstep : ∀ a b op, op < 4 →
      f (binOp m₁ op a b) = 0 ∨ f (binOp m₁ op a b) = f a ∨
      f (binOp m₁ op a b) = f b ∨
      ∃ op' < 4, f (binOp m₁ op a b) = binOp m₂ op' (f a) (f b))
    {bank : List Nat} {w : Nat} (h : GateBin m₁ bank w) :
    GateBin m₂ (bank.map f) (f w) := by
  obtain ⟨a, b, op, hop, ha, hb, rfl⟩ := h
  have ha' := avail_map_transport hzero ha
  have hb' := avail_map_transport hzero hb
  rcases hstep a b op hop with hz | he | he | ⟨op', hop', he⟩
  · refine ⟨0, 0, 0, by omega, Or.inl rfl, Or.inl rfl, ?_⟩
    rw [hz]
    change 0 = canon m₂ (0 &&& 0)
    simpa using (canon_zero m₂).symm
  · refine ⟨f a, f a, 0, by omega, ha', ha', ?_⟩
    rw [he]
    change f a = canon m₂ (f a &&& f a)
    simpa using (hcanon a).symm
  · refine ⟨f b, f b, 0, by omega, hb', hb', ?_⟩
    rw [he]
    change f b = canon m₂ (f b &&& f b)
    simpa using (hcanon b).symm
  · exact ⟨f a, f b, op', hop', ha', hb', he⟩

theorem builds_map_transport {m₁ m₂ : Nat} {f : Nat → Nat}
    (hgate : ∀ {bank w}, GateBin m₁ bank w → GateBin m₂ (bank.map f) (f w))
    {bank vs : List Nat} (h : BuildsBin m₁ bank vs) :
    BuildsBin m₂ (bank.map f) (vs.map f) := by
  induction vs generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    exact ⟨hgate h.1, ih h.2⟩

theorem lower_map_transport {m₁ m₂ : Nat} {f : Nat → Nat}
    (hzero : f 0 = 0)
    (hgate : ∀ {bank w}, GateBin m₁ bank w → GateBin m₂ (bank.map f) (f w))
    {stock : List Nat} {goal k : Nat}
    (h : LowerBin m₂ (stock.map f) (f goal) k) : LowerBin m₁ stock goal k := by
  intro vs hb ha
  have hm := builds_map_transport hgate hb
  have hg := avail_map_transport hzero ha
  rw [List.map_append] at hg
  simpa using h (vs.map f) hm hg

theorem gate_avail_weaken_transport {mask : Nat} {b₁ b₂ : List Nat}
    (hsub : ∀ w, Avail b₁ w → Avail b₂ w) {w : Nat}
    (h : GateBin mask b₁ w) : GateBin mask b₂ w := by
  obtain ⟨a, b, op, hop, ha, hb, he⟩ := h
  exact ⟨a, b, op, hop, hsub a ha, hsub b hb, he⟩

theorem builds_avail_weaken_transport {mask : Nat} {b₁ b₂ vs : List Nat}
    (hsub : ∀ w, Avail b₁ w → Avail b₂ w)
    (h : BuildsBin mask b₁ vs) : BuildsBin mask b₂ vs := by
  induction vs generalizing b₁ b₂ with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_avail_weaken_transport hsub h.1, ih ?_ h.2⟩
    intro w hw
    rcases hw with rfl | hw
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr List.mem_cons_self
      · exact avail_weaken (fun x hx => List.mem_cons_of_mem v hx) (hsub w (Or.inr hw))

theorem lower_avail_weaken_transport {mask : Nat} {b₁ b₂ : List Nat} {goal k : Nat}
    (hsub : ∀ w, Avail b₁ w → Avail b₂ w)
    (h : LowerBin mask b₂ goal k) : LowerBin mask b₁ goal k := by
  intro vs hb ha
  apply h vs (builds_avail_weaken_transport hsub hb)
  rcases ha with rfl | ha
  · exact Or.inl rfl
  · rcases List.mem_append.mp ha with ha | ha
    · exact Or.inr (List.mem_append_left b₂ ha)
    · exact avail_weaken (fun x hx => List.mem_append_right vs hx) (hsub goal (Or.inr ha))

theorem lower_transport {m₁ m₂ : Nat} {f : Nat → Nat}
    (hzero : f 0 = 0)
    (hgate : ∀ {bank w}, GateBin m₁ bank w → GateBin m₂ (bank.map f) (f w))
    {stock₁ stock₂ : List Nat} {goal₁ goal₂ k : Nat}
    (hstock : ∀ w ∈ stock₁, Avail stock₂ (f w))
    (hgoal : f goal₁ = goal₂)
    (h : LowerBin m₂ stock₂ goal₂ k) : LowerBin m₁ stock₁ goal₁ k := by
  apply lower_map_transport hzero hgate
  rw [hgoal]
  apply lower_avail_weaken_transport ?_ h
  intro w hw
  rcases hw with rfl | hw
  · exact Or.inl rfl
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact hstock v hv

theorem lower_pull_transport (p : Nat → Nat) (n : Nat) {m₁ m₂ : Nat}
    (hmask : pull p n m₁ = m₂)
    {stock₁ stock₂ : List Nat} {goal₁ goal₂ k : Nat}
    (hstock : ∀ w ∈ stock₁, Avail stock₂ (canon m₂ (pull p n w)))
    (hgoal : canon m₂ (pull p n goal₁) = goal₂)
    (h : LowerBin m₂ stock₂ goal₂ k) : LowerBin m₁ stock₁ goal₁ k := by
  have hzero : canon m₂ (pull p n 0) = 0 := by rw [pull_zero, canon_zero]
  apply lower_transport (f := fun w => canon m₂ (pull p n w)) hzero ?_ hstock hgoal h
  intro bank w hw
  apply gate_map_transport hzero (fun v => canon_idem m₂ (pull p n v)) ?_ hw
  intro a b op _
  simpa only [hmask] using canon_pull_binOp p n m₁ op a b



def stockFor (mask : Nat) : List Nat :=
  rawVars.foldl (fun acc w =>
    let v := canon mask w
    if Nat.beq v 0 || acc.contains v then acc else acc ++ [v]) []

def goalFor (mask : Nat) : Nat := canon mask 0xfee8eac0ece08000

def aliasCheck (p : Nat → Nat) (source target : Nat) : Bool :=
  Nat.beq (pull p 64 source) target &&
    ((stockFor source).all (fun w =>
      let v := canon target (pull p 64 w)
      Nat.beq v 0 || (stockFor target).contains v) &&
      Nat.beq (canon target (pull p 64 (goalFor source))) (goalFor target))

theorem lowerAlias (p : Nat → Nat) {source target k : Nat}
    (checked : aliasCheck p source target = true)
    (h : LowerBin target (stockFor target) (goalFor target) k) :
    LowerBin source (stockFor source) (goalFor source) k := by
  unfold aliasCheck at checked
  simp only [Bool.and_eq_true, Nat.beq_eq] at checked
  rcases checked with ⟨hm, hs, hg⟩
  apply lower_pull_transport p 64 hm ?_ hg h
  intro w hw
  have hv := List.all_eq_true.mp hs w hw
  unfold Avail
  simpa only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] using hv

def lowerEmptyCheck (mask : Nat) (stock : List Nat) (goal fuel : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat)) : Bool :=
  Nat.beq (goal &&& mask) goal &&
    (!(Nat.beq goal 0) &&
      (stock.all (fun w => Nat.beq (canon mask w) w) &&
        (decide stock.Nodup &&
          (bounds.all (fun b => Nat.beq (mask &&& b.1) b.1 &&
            (Nat.beq (canon b.1 goal) b.2.2.2 && !(Nat.beq b.2.2.2 0))) &&
            dagCheckRootsF mask goal bounds (fun _ _ => false) stock fuel))))

theorem lowerEmpty {mask : Nat} {stock : List Nat} {goal fuel : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    (known : KnownBin bounds)
    (checked : lowerEmptyCheck mask stock goal fuel bounds = true) :
    LowerBin mask stock goal (fuel + 1) := by
  unfold lowerEmptyCheck at checked
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at checked
  obtain ⟨hmask, hgoal, hstock, hnd, hbounds, hroots⟩ := checked
  have sub : ∀ b ∈ bounds, mask &&& b.1 = b.1 := by
    intro b hb
    have h := List.all_eq_true.mp hbounds b hb
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    exact h.1
  have goals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
    intro b hb
    have h := List.all_eq_true.mp hbounds b hb
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    exact ⟨h.2.1, ne_of_beq_false h.2.2⟩
  refine lowerDagF (mask := mask) (goal := goal) (fuel := fuel) (count := 0)
    (stock := stock) (bounds := bounds) (forest := fun _ => (0, 0))
    (links := fun _ _ => none) hmask (ne_of_beq_false hgoal) hstock
    (of_decide_eq_true hnd) known sub goals hroots ?_
  intro i _ hi
  exact absurd hi (Nat.not_lt_zero _)

def lowerFullCheck (mask : Nat) (stock : List Nat) (goal fuel count : Nat)
    (bounds : List (Nat × List Nat × Nat × Nat))
    (forest : Nat → Nat × Nat) (links : Nat → Nat → Option Nat) : Bool :=
  Nat.beq (goal &&& mask) goal &&
    (!(Nat.beq goal 0) &&
      (stock.all (fun w => Nat.beq (canon mask w) w) &&
        (decide stock.Nodup &&
          (bounds.all (fun b => Nat.beq (mask &&& b.1) b.1 &&
            (Nat.beq (canon b.1 goal) b.2.2.2 && !(Nat.beq b.2.2.2 0))) &&
            dagCheckRootsF mask goal bounds
              (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel))))

theorem lowerFull {mask : Nat} {stock : List Nat} {goal fuel count : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    {hints : Nat → Nat}
    (known : KnownBin bounds)
    (checked : lowerFullCheck mask stock goal fuel count bounds forest links = true)
    (nodes : ∀ j, 0 ≤ j → j < count →
      dagCheckNodeF mask goal (hintBounds bounds (hints j)) count
        (dagTraceF mask stock fuel forest) links j = true) :
    LowerBin mask stock goal (fuel + 1) := by
  unfold lowerFullCheck at checked
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at checked
  obtain ⟨hmask, hgoal, hstock, hnd, hbounds, hroots⟩ := checked
  have sub : ∀ b ∈ bounds, mask &&& b.1 = b.1 := by
    intro b hb
    have h := List.all_eq_true.mp hbounds b hb
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    exact h.1
  have goals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
    intro b hb
    have h := List.all_eq_true.mp hbounds b hb
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    exact ⟨h.2.1, ne_of_beq_false h.2.2⟩
  refine lowerDagF hmask (ne_of_beq_false hgoal) hstock
    (of_decide_eq_true hnd) known sub goals hroots ?_
  intro j hj hlt
  exact dagCheckNodeF_hints goals (nodes j hj hlt)

def sparseHintsF (index data indexBits sizeBits keyBits i : Nat) : Nat :=
  let code := unpackF index indexBits i
  let offset := Nat.shiftRight code sizeBits
  let count := Nat.land code (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
  Nat.rec 0 (fun j acc => Nat.lor acc
    (Nat.shiftLeft 1 (unpackF data keyBits (Nat.add offset j)))) count

def hashMixF (word : Nat) : Nat :=
  let a := ((word ^^^ (word >>> 30)) * 0xbf58476d1ce4e5b9) &&& 0xffffffffffffffff
  let b := ((a ^^^ (a >>> 27)) * 0x94d049bb133111eb) &&& 0xffffffffffffffff
  b ^^^ (b >>> 31)

def hashWordsF (words : List Nat) : Nat → Nat :=
  List.rec (fun h => hashMixF h)
    (fun word _ next h => next (((h ^^^ word) * 0x100000001b3) &&& 0xffffffffffffffff)) words

def hashStateF (fuel : Nat) (words : List Nat) : Nat :=
  hashWordsF words (0xcbf29ce484222325 ^^^ fuel)

def hashMatchF
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel : Nat) (words : List Nat) (dest : Nat) : Option Nat :=
  match states dest with
  | none => none
  | some saved =>
    Bool.rec none
      (Bool.rec none (some dest) (eqListN saved.2.1 words))
      (Nat.beq saved.1 fuel)

def hashLookupF (count : Nat)
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel : Nat) (words : List Nat) : Option Nat :=
  let h := hashStateF fuel words
  let a := hashMixF h % count
  match hashMatchF states fuel words a with
  | some dest => some dest
  | none =>
    let b := hashMixF (h ^^^ 0x9e3779b97f4a7c15) % count
    match hashMatchF states fuel words b with
    | some dest => some dest
    | none => hashMatchF states fuel words
        (hashMixF (h ^^^ 0xd1b54a32d192ed03) % count)

def hashChildF (mask : Nat) (stock : List Nat) (fuel : Nat)
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (parent token : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  Bool.rec
    (match states (Nat.sub parent 1) with
     | none => none
     | some saved => childStateF mask token saved)
    (Bool.rec none (some (fuel, subsetWordsF stock token, []))
      (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
    (Nat.beq parent 0)

def hashLinksF (mask : Nat) (stock : List Nat) (fuel count : Nat)
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (parent token : Nat) : Option Nat :=
  match hashChildF mask stock fuel states parent token with
  | none => none
  | some child => hashLookupF count states child.1 child.2.1

def hashMatchTagF (fingerprints : Nat → Nat)
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel : Nat) (words : List Nat) (tag dest : Nat) : Option Nat :=
  Bool.rec none (hashMatchF states fuel words dest)
    (Nat.beq (fingerprints dest) tag)

def hashLookupTagF (count : Nat) (fingerprints : Nat → Nat)
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel : Nat) (words : List Nat) : Option Nat :=
  let h := hashStateF fuel words
  let tag := h &&& 15
  let a := hashMixF h % count
  match hashMatchTagF fingerprints states fuel words tag a with
  | some dest => some dest
  | none =>
    let b := hashMixF (h ^^^ 0x9e3779b97f4a7c15) % count
    match hashMatchTagF fingerprints states fuel words tag b with
    | some dest => some dest
    | none => hashMatchTagF fingerprints states fuel words tag
        (hashMixF (h ^^^ 0xd1b54a32d192ed03) % count)

def hashLinksTagF (mask : Nat) (stock : List Nat) (fuel count : Nat)
    (fingerprints : Nat → Nat)
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (parent token : Nat) : Option Nat :=
  match hashChildF mask stock fuel states parent token with
  | none => none
  | some child => hashLookupTagF count fingerprints states child.1 child.2.1

def m (i : Nat) : Nat := unpackF 0xffffffffffffffff55ff55ff55ff55ff55555555ffffffff00ff00ffffffffff000f000fffffffff00ff00aaffffaaaa00ff0055ffff555500f500f5f5f5f5f500000000ff44ff44007700777777777700000000ffccaa8800000000fcccfccc00cc00cc0000cccc00f000a000c0008000a800a800a8000000000000fac800000050005000a000a0ffffccccffffccccfffff0f0fffff0f0fcfcfcfcfcfcfcfc54fc54fc54fc54fc00ff00f0fffff0f0fcfcfcfcfcfc0000fcfc0000fcfcfcfc5454fcfc5454fcfc5f5f5f5f5f5f5f5f5555ffff5555ffff33ff33ff33ff33ff33333333ffffffff0f0f0f0fffffffff00ffffff00ffffff00ff33ff00ff33ff00ff0fff00ff0fff00ff00ff00ffffff00fff0f000fff0f000fc00f000fc00f000fcfcfc00fcfcfc000f0f0f00ffffff0000ff0000ffffff0000aaaa5555ffff000fff0f000fff0f00ff00ff0000ffff005f5f5f005f5f5f0033333300ffffff00ff00ff0044004400aa00aa00ff00aa007777770077777700a8a8a800a8a8a8000aaa0a000aaa0a000a000000fa0000003000c0003000c000fc000000fc000077777777777777770fff0fff0fff0fff0000ffffffffffff00003333ffffffff00000f0fffffffff0000f0f0fffff0f00000ccccffffcccc0000ffff5555ffff0000ffff00ffffff0000fcfcfcfcfcfc0000ff00aa00ff000000aaaaaa00aaaa00005555ffff5555000000ffffff00ff000055ff55ff55ff0000f0f000f0f0f00000cccc4444cccc00005f5f5f5f5f5f000033ff33ff33ff000033cc000000000000ffffffff00000000ffff555555550000fa00fa00fa000000aa88aa88aa880000fc00fc00fc0000000000ffffc0c00000ff00ff0000000000ff00330033000000aaaa0a0a0a0a000044004444440000005f005f005f00f0fff0fff0fff0ffffff0000ffffffffdddddddddddddddddddd0000ddddddddd0ddd0ddd0ddd0ddddddd0d0ddddd0d0dd880000dd880000d8d80000d8d80000d0d0d0d080808080d0d08080d0d080801d1d00001d1d000011dd000011dd00001010d0d01010d0d010101010d0d0d0d0545400005454000050505050404040405050404050504040dddd0d0ddddd0d0dd0d0ddddd0d0ddddc0ccf0ffc0ccf0ff5555505050505050105000401050004000000444044404440444044404440444ff0fff0fff0fff0fffffffff0000ffffbbbbbbbbbbbbbbbb11111111bbbbbbbb9999999999999999999999990000000099990000999900009900990099009900bb88bb8800000000bb00bb0088008800b8b80000b8b80000b0b08080b0b0808030203020302000000022222200aaaaaaffffffffaaaaaaaafff0fff0fff0fff0ffffffffff00ff00ffaaffaaffaaffaa55aa55aa55aa55aa0000000055aa0000ffffaaaaffffaaaaffffffffffff0000eeeeeeeeeeeeeeeeeeeee0e0eeeee0e000ee00e000000000e4e4e4e4e4e4e4e4ccccccccffff0000cc00cc00ff0000000000e0e00000e00000000000ee00e000060006000600060000006666000000004400440000440044ffffff00ffffff00ffccffccffccffccffffffffccccccccfffffffff0f0f0f0fafafafafafafafa00fa00fafafafafa00fa00fa00c800c800000000fafafa0000000000c8c8c80000fa000000c8000032323232fafafafa00ffffff00cccccc00aaaaaa008888885a5a5a5a5a5a5a5a00ffff0000ffff0000aaaa0000aaaa000022220000222200aaffaaffaaffaaffff55ff55ff55ff55ffffffff55555555ff00ff00ffffffffffffffff00ff00ffaaaaaaaaffffffff3f3f3f3f3f3f3f3f3333ffff3333ffff0f0fffff0f0fffff0f0ff0f00f0ff0f000ff00ffff00ff00070777770707777700003f3f3f3f3f3f00000f000f00000044444444ffffffff22222222ffffffff44ff44ff44ff44ff0f000f00ffffffff22ff22ff22ff22ff00ff00ffffff00ff00005555ffffffff55f555f555f555f555555555ffff555500f000f0ffffffff00f000f00000f0f005ff05ff05ff05ff5f555f555f555f555555ffff5555555500ffffff00ff00ff0000ffff00ff00ff0033ccff00000000557755775577557700ff00ff0fff0ffff0f00000ffffffff5555555577777777000000ffffffffff00000000fcfcfc00cccc0000fffffffff0ff00fff0ff00ffdddd5555dddd555555dd55dd55dd55dd00ff00fff0fff0ffd5d5d5d5d5d5d5d5c0ffc0ffc0ffc0ffc00cc00cc00cc00cc0ccc0ccc000c000000cc0cc000cc0cc55555555dddddddd55550000ffffffff50ff50ff50ff50ff00ff0000fffffffffcfc5454fcfc5454f5f5c4c4f5f5c4c4ccffc0f0ccffc0f0fcfc00fcfcfc00fcf0f0c0c0ffffccccccccc0c0fffff0f000000000cc88c080000000007744000000000000ffcc0000aaff0055aaff0055ff550055ff550055cc00cc00ccffccfff0f0f0f055555555cccccccc00ff00ffa0a0a0a0f5f5f5f55555f0f05555f0f05f5f50505f5f50500000f5f5f5f5f5f50000ccffccffccff30303030fcfcfcfc0ccc0ccc0fff0fff33ff00cc33ff00cc77770077777700770fff05550fff055570707070777777771010000054540000fafa3232fafa32320c0c0c0cfcfcfcfc00ffcccc00ffcccc00fa00c800fa00c800ff00cc00cc00cc00ff00cc00f000c000000000fcfca8a800000000fc00a80000fa000000fa0000ffcc0f0cffcc0f0cf3f3a2a2f3f3a2a2f0f0ffffc0c0cccccfcfcf00cfcfcf00ccccffffc0c0f0f03f3f3f3f3f003f003f3f3f3f2a2a2a2a3322ffaa3322ffaa5f5f005f5f5f005f3333ffff3300ff005050f0f05555ffff33ff115533ff115531313131f5f5f5f50f0fffff0a0aaaaa0f0affaa0f0affaa0f0a00000c0800000c080c080c0800005f0a5f0a5f0a5f0a3a3a3a3a3a3a3a3a3f0c3f0c3f0c3f0c33333333aaaaaaaa0f0f0f0fff00ff0033aa33aa33aa33aa3333aaaa3333aaaa0f0fff000f0fff00fcfc0c0cfcfc0c0cf0f0ccccf0f0ccccccccf0f0ccccf0f0ccccc0c0c0c0c0c0ccccc000ccccc00000cc00c0ccccc0c00c0cc0c00c0cc0c0ccccf0f000000000ccccc0c00000c0c0cccc0000c0c0c0c0cc0cc000cc0cc000c0ccc000c0ccc00000cc00c000880080004c0040004c004004044040040440400c0f0c0fccffccff00cccccc00ffffff004c004c00400040000c000000fc0000000c0c0c00cccccc5555ffff0000aaaa3333ffff0000cccc0f0fffff0000f0f000ffffff0000ff00000fff0f00000000000ff0ff000000000000c8c80000c800005f5f5f00000000ff00cc00ffffccccfcfcfcfc00fc00fcaaaaa0a0fffff0f0ff55cc44ff55cc44fcfcfcfc54545454aaffa0f0aaffa0f00070007000400040f0f000f0ffff00ffcccc4444ffff5555c4f5c4f5c4f5c4f5c4c4c4c480808080c0f0c0f0c000c000aa0aaa0aa000a000444444444040404000f000f000c000c000f000a000f000a033337777333377770f0f0fff0f0f0fff555500005555ffff505f505f505f505f11dd11dd11dd11dd11111111dddddddd000f000ff0fff0ff00ff000000ffffff00cc000000cccccc00aa000000aaaaaa0000000000f0c0c0333333ff333333ff333333333f3f3f3f0f0f5f5f0f0f5f5f0f0f0f0f3f3f3f3f0505ffff0505ffff0033ffff0033ffff50505050f0f0f0f01b1b1b1b1b1b1b1b1111bbbb1111bbbb55ff000055ff000000cc00cccccccccc00cc00cccc00cc00004400444400440000cc00c000cc00c0303f303f303f303f37373737373737370f3f0f3f0f3f0f3f0000ffff3333ffff0000ffff0f0fffff5500ff000000ff0033000000ff00ff003030f0f00000f0f00c0ccccc0000cccc0a0a0000aaaaaaaa00aaaaaa0000aaaa0000cc00ff00ff0077005500770055005f0f5f0f000000003f0f00003f0f000030ff30ff000000000cff0cff000000000aaa00aa0aaa00aa75757575000000005d5d5d5d000000003b3b00003b3b0000000ff0ff000ff0ff5500dd005500dd0033bb33bb000000003030b0b03030b0b00c0ccc0c0c0ccc0c00aaa0aa00aaa0aa333333330000ffff333300003333ffff0f0f0f0f0000ffff0f0f00000f0fffff000f000fff0fff0f000f0000ff0f000033003300bb00bb000a0a0a0aaa0aaa0a0000a0a0aaaaaaaa777077700000000077007700770000005f4c5f4c000000005500ff004400cc003f2a00003f2a000033002200ff00aa0032fa32fa000000003030f0f02020a0a00eee0eee000000000c0ccccc0c00cc000aaa0aaa0aaa00000a0a0a00aaaaaa0000aaaaaa00a0a0a00000ee00ee00ee000000aaa0aaa0aaa00000aaa00000888000000000aaa08880ff33ff3300000000ff0fff0f00000000ff0f0000ff0f0000ff00ff0033003300ff00ff000000ff00ff005500ff005500ff000000ff00ff00f5f5f5f500000000f0fff0ff00000000f0f0f0f00000f0f0dddddddd00000000dd00dd00dd00dd00ccffccff00000000cccccccc0000cccccc0ccc0ccc0ccc0ccc00cc00ff00ff00bbbbbbbb00000000bbbb0000bbbb0000bb00bb00bb00bb00b0b0b0b0b0b0b0b0afafafaf00000000aaaaaaaa0a0a0a0aaaaaaaaa0000aaaaaaaa00aaaaaa00aaaaaa0000aaaaaaaaaa0aaa0aaa0aaa0aaa00ff00aa00ff00aa00aaaaaa00aaaaa0aaa0aaa0aaa0aaa0a0a0a0aaaaaaaaa0a0a0a00a0a0a0afff0fff000000000ffccffcc00000000ffaa0000ffaa0000ff00ff00ff000000ff00ff00cc00cc00ff00aa00ff00aa00fafafafa00000000f0f0f0f0a0a0a0a0eeeeeeee00000000ee00ee00ee00ee00cccccccccc00cc00aaaaaaaaaaaa0000aaaaaaaaa0a0a0a0aaaaaa00aaaaaa00aaa0aaa0aaa0aaa00aa00aa00aa00aa00000aaaaaaaa000000002222222200000220022002200220000000003c3c0000555f0000555f0000505050505050f0f011ff000011ff000010101010f0f0f0f000cc00cc00cccccc000c000ccccccccc000c000ccc0ccc0c000c000cc0ccc0cc000000aaaaaa00aa000000004444cc00000000004444c0c05555555500440044550055005544554400ff00ff0050005000aa00aa00fa00fa00000000ff55ff0000000000aaffaaaa00000000aafaaafa000000000afa0000ffff0000ffff0000f0f0f0f0f0f0f0f0cccccccccccccccc444444444444444400000000ffff00005555555540404040554455005544550000ff00ff00c000c000fa00aa00fa00aa00000000ffccff0000000000fafaaaaa00000000fafa0000f0ff5055f0ff5055dddd00dddddd00ddd0d0d0d0ddddddddf5f50000f5f5f5f5ccff0000ccffccffc0ccc0ccf0fff0ffff000000ff550000f0f0f0f000500050cccccccc00440044cc00cc00cc44cc44aaaa0000aaff0000a0a0a0a0a0f0a0f0770000007777000070707070007000700ccc0ccc044404440aaa00000fff00000000cc44cc44cc440000a0f0a0f0a0f0000000700070007000000000077700005f5f00005f5f00005050f0f05050f0f033ff000033ff0000ddccddcc00000000dc00dc00dc00dc00cc0ccc0ccc00cc00cc08cc08cc08cc08bbbbaaaa00000000bbbb0000aaaa0000bbaa0000bbaa0000bb00aa00bb00aa00babababa00000000ba00ba00ba00ba00b0b0b0b0a0a0a0a0b0a0b0a0b0a0b0a0afafaaaa00000000aeaeaeae00000000aa0aaa00aa0aaa00aa08aa08aa08aa08aa00fa00aa00fa00aa00ee00aa00ee00aa00aaa0aa00aaa0aa00aa88aa00aa88a0a8a0a8a0a8a0a830303030f0f0f0f00c0c0c0ccccccccc00cccccc00cccccc00cc00cc00c000c0774400007744000070707070404040404c4c4c4c404040404444cc004444cc0033000000ffcc000030f030f000c000c00ccc0ccc00c000c00afa00000afa00000a0a0000fafa000000f0a0a000f0a0a00000cc00cccccc000000a0a0f0f0a0a0000000a000f000a000000000f0c0a08000000000a8a8a8000000000000f0a0a0ff550000ff000000ff33ff0000000000ff0fff0000000000ff0f0000ff000000ff005500ff000000f5f5f0f000000000f5f0f5f000000000ccffcccc00000000aaff0000aaaa0000aaaa00aaaaaa0000ff0000ffff0000fff0f0f0f00f0f0f0fcccccccc33333333cc33cc33cc33cc33aaaa5555aaaa5555a5a5a5a5a5a5a5a5a5a5a5a5000000009090909090909090ffcc0000ffcc0000fafa0000fafa0000f0f0f0f0c0c0c0c0f0f0a0a0f0f0a0a0ccccccccc0c0c0c0cccccc00cccccc004444440044444400ff30ff3000000000ff0cff0c00000000ff0a0000ff0a0000ff00ff0033000000ff00ff0030003000ff00ff000000f000ff00ff000000cc00ff005000ff005000ff000000ff00aa00f0faf0fa00000000f0f0f0f050005000f0f0f0f00000f000f0f0f0f00000a0a0cceeccee00000000cccccccc00880088cccccccc0000cc00cccccccc00008888cc00cc00fc00fc00cc00cc00ee00ee00cc00cc00cc88cc88aaaaaaaa0a0a0000aaaaaaaa08080808aaaaaaaa0000a0a0aaaaaaaa00008888aaaa0088aaaa0088aaaa0000aaaaaa00aaaa0000aaaa8888a0a0a0a0f0a0f0a0a0a0a0a0aaa0aaa0a0a0a0a0a8a8a8a8555550005555500000ff008800ff008800000000f8f8f8f8555555005050500000ff00aa00cc008800000000fac8fac84c4c4c4c004c004c4400cc004444cccc33110000ff55000030f030f0105010500a0f0000aaff000000a0a0a000f0f0f000a000a000500050777700007700000070707070700070003f3f00002a2a00003030f0f03000f0003020f0a03020f0a00ccc0ccc088808880c0ccccc080888880c08cc880c08cc880000cc88cc88cc883f3f00003f0000000fff00000aaa00000000f0a0f0a0f0a00000a8a8a8a8a8a8ffff000000000000f000f000f000f0008888888888888888550055000055005500aa00aa0055005500000000aa55aa55153f0000153f0000135f135f00000000110033005500ff00101050503030f0f00777077700000000000c00cc0c0ccccc000a0a0a00aaaaaa000077007700770000000aaa0aaa0aaa11110000555500001050105010501050004c004c004c004c000f000000ff0000000000004444cccc0000000000f0f0f055550000000000005500550000000000550000550000000055000000005500005050000005050000500050005000500050005000050005005000500000500050500000505000005033330000000000003300000033000000330000000033000030303030000000003030030300000000300030003000300030003000003000303000030030000300111100004444000010401040104010400f0f0000000000000c0c0c0c000000000c0c0303000000000a0a00000a0a00000a0a00000505000008080808080808080808080804040404080802020808020200ff00000000000000cc00000033000000aa00aa0000000000aa00550000000000aa000000550000008800880088008800880088004400440088008800220022008800440088004400700070007000700048004800480048000f000000f000000000f0000000f0000000cc000000cc000000c3000000c3000000a0a00000a0a00000a0500000a0500000888800008888000088440000884400008282000082820000444444444444000000f000f000f000000000f0f0c0c000000000f0f0a0a000000000f000f00000000000cccccc0000000000ccccc0c000000000c030c03000000000aa55000000000000aa00aa0000000000a500a50000000000a050a050000000008888888800000000884488440000000088228822000000008484848400000000777700000000000044448888000000000fff00000000000000f0f000151500003f3f000015003f0015003f0013135f5f00000000103050f0103050f0070777770000000007007700070077000700070077007700040c44cc040c44cc040444440c0ccccc03330fff00000000030f33ff00000000030033000f00ff0002220aaa02220aaa022202220aaa0aaa02020a0a2222aaaa0077777700000000003f00003f3f0000003000f03030f0f0002a2a2a002a2a2a00003f003f003f0000002a2a2a2a2a2a000022aa22aa22aa 64 i
def k (i : Nat) : Nat := unpackF 0xdbbb9988777754443bbb99999bbbbbb999969988888877775434bbb9999999887777777387777655545bbb999555555554448887444bbb89666555545bbbb83bbb9488544334bbbbb977449979953aaaaaaaaa887739999999999599997599999799999996559999999999444999999999999999949997777449999999999999994499999999999666555555443994459999554599999948885554448888888855488888888888534888888888888888888888888888888885888888888888888888448888888888888888888888888888886888888888888888553337777775554477777774999447777774888888777777777777447777777777777777777777777774777777777777444477777777778888886677777747777777777777777777777777777777777777777774777777777777777777777777777755555544444444444444444444444444444444444444444444444444444444444444444445555555555555555555555 4 i
def s (i : Nat) : List Nat := stockFor (m i)
def g (i : Nat) : Nat := goalFor (m i)
def e (i : Nat) : Nat × List Nat × Nat × Nat := (m i, s i, k i, g i)
def cert (i : Nat) : Prop := LowerBin (m i) (s i) (g i) (k i)
theorem kc {i : Nat} {bs : List (Nat × List Nat × Nat × Nat)} (h : cert i) (hs : KnownBin bs) : KnownBin (e i :: bs) := kb1 (b := e i) h hs
def qaa (x : Nat) : Nat := unpackF 0xffef7cefae78df6d74cf2c707de75c6da6585d65544d2450beeb6caeaa689e69648e28603ce34c2ca2481c61440c2040 6 x
def qab (x : Nat) : Nat := unpackF 0xffef7cefae78beeb6caeaa687de75c6da6583ce34c2ca248df6d74cf2c709e69648e28605d65544d24501c61440c2040 6 x
def qac (x : Nat) : Nat := unpackF 0xffef7cefae787de75c6da658beeb6caeaa683ce34c2ca248df6d74cf2c705d65544d24509e69648e28601c61440c2040 6 x
def qad (x : Nat) : Nat := unpackF 0xffef7cdf6d74efae78cf2c70beeb6c9e6964aeaa688e28607de75c5d65546da6584d24503ce34c1c61442ca2480c2040 6 x
def qae (x : Nat) : Nat := unpackF 0xffef7cdf6d74efae78cf2c707de75c5d65546da6584d2450beeb6c9e6964aeaa688e28603ce34c1c61442ca2480c2040 6 x
def qaf (x : Nat) : Nat := unpackF 0xffef7cdf6d74beeb6c9e69647de75c5d65543ce34c1c6144efae78cf2c70aeaa688e28606da6584d24502ca2480c2040 6 x
def qag (x : Nat) : Nat := unpackF 0xffef7cbeeb6cefae78aeaa68df6d749e6964cf2c708e28607de75c3ce34c6da6582ca2485d65541c61444d24500c2040 6 x
def qah (x : Nat) : Nat := unpackF 0xffef7cbeeb6cefae78aeaa687de75c3ce34c6da6582ca248df6d749e6964cf2c708e28605d65541c61444d24500c2040 6 x
def qai (x : Nat) : Nat := unpackF 0xffef7cbeeb6cdf6d749e6964efae78aeaa68cf2c708e28607de75c3ce34c5d65541c61446da6582ca2484d24500c2040 6 x
def qaj (x : Nat) : Nat := unpackF 0xffef7cbeeb6c7de75c3ce34cefae78aeaa686da6582ca248df6d749e69645d65541c6144cf2c708e28604d24500c2040 6 x
def qak (x : Nat) : Nat := unpackF 0xffef7c7de75cefae786da658df6d745d6554cf2c704d2450beeb6c3ce34caeaa682ca2489e69641c61448e28600c2040 6 x
def qal (x : Nat) : Nat := unpackF 0xffef7c7de75cefae786da658beeb6c3ce34caeaa682ca248df6d745d6554cf2c704d24509e69641c61448e28600c2040 6 x
def qam (x : Nat) : Nat := unpackF 0xffef7c7de75cdf6d745d6554beeb6c3ce34c9e69641c6144efae786da658cf2c704d2450aeaa682ca2488e28600c2040 6 x
def qan (x : Nat) : Nat := unpackF 0xffef7c7de75cbeeb6c3ce34cefae786da658aeaa682ca248df6d745d65549e69641c6144cf2c704d24508e28600c2040 6 x
def qao (x : Nat) : Nat := unpackF 0xffef7c7de75cbeeb6c3ce34cdf6d745d65549e69641c6144efae786da658aeaa682ca248cf2c704d24508e28600c2040 6 x
def qap (x : Nat) : Nat := unpackF 0xffeefaf7ce78df6cf2d74c70beeaeab6ca689e68e29648607de6da75c6585d64d25544503ce2ca34c2481c60c2144040 6 x
def qaq (x : Nat) : Nat := unpackF 0xffeefaf7ce78df6cf2d74c707de6da75c6585d64d2554450beeaeab6ca689e68e29648603ce2ca34c2481c60c2144040 6 x
def qar (x : Nat) : Nat := unpackF 0xffeefadf6cf2f7ce78d74c70beeaea9e68e2b6ca689648607de6da5d64d275c6585544503ce2ca1c60c234c248144040 6 x
def qas (x : Nat) : Nat := unpackF 0xffeefadf6cf2f7ce78d74c707de6da5d64d275c658554450beeaea9e68e2b6ca689648603ce2ca1c60c234c248144040 6 x
def qat (x : Nat) : Nat := unpackF 0xffeefabeeaea7de6da3ce2caf7ce78b6ca6875c65834c248df6cf29e68e25d64d21c60c2d74c70964860554450144040 6 x
def qau (x : Nat) : Nat := unpackF 0xffeefa7de6daf7ce7875c658df6cf25d64d2d74c70554450beeaea3ce2cab6ca6834c2489e68e21c60c2964860144040 6 x
def qav (x : Nat) : Nat := unpackF 0xffeefa7de6daf7ce7875c658beeaea3ce2cab6ca6834c248df6cf25d64d2d74c705544509e68e21c60c2964860144040 6 x
def qaw (x : Nat) : Nat := unpackF 0xffeefa7de6dabeeaea3ce2caf7ce7875c658b6ca6834c248df6cf25d64d29e68e21c60c2d74c70554450964860144040 6 x
def qax (x : Nat) : Nat := unpackF 0xffedf6f7cd74efacf2e78c70bee9e6b6c964aea8e2a688607de5d675c5546da4d26584503ce1c634c1442ca0c2248040 6 x
def qay (x : Nat) : Nat := unpackF 0xffedf6efacf2f7cd74e78c70bee9e6aea8e2b6c964a688607de5d66da4d275c5546584503ce1c62ca0c234c144248040 6 x
def qaz (x : Nat) : Nat := unpackF 0xffedf6bee9e6f7cd74b6c964efacf2aea8e2e78c70a688607de5d63ce1c675c55434c1446da4d22ca0c2658450248040 6 x
def qaA (x : Nat) : Nat := unpackF 0xffebeef7cb6cdf69e6d749647de3ce75c34c5d61c6554144efaaeae78a68cf28e2c708606da2ca6582484d20c2450040 6 x
def qaB (x : Nat) : Nat := unpackF 0xffebeef7cb6c7de3ce75c34cefaaeae78a686da2ca658248df69e6d749645d61c6554144cf28e2c708604d20c2450040 6 x
def qaC (x : Nat) : Nat := unpackF 0xffebeeefaaeadf69e6cf28e2f7cb6ce78a68d74964c708607de3ce6da2ca5d61c64d20c275c34c658248554144450040 6 x
def qaD (x : Nat) : Nat := unpackF 0xffebeedf69e6f7cb6cd74964efaaeacf28e2e78a68c708607de3ce5d61c675c34c5541446da2ca4d20c2658248450040 6 x
def qaE (x : Nat) : Nat := unpackF 0xffebeedf69e6f7cb6cd749647de3ce5d61c675c34c554144efaaeacf28e2e78a68c708606da2ca4d20c2658248450040 6 x
def qaF (x : Nat) : Nat := unpackF 0xffebeedf69e6efaaeacf28e2f7cb6cd74964e78a68c708607de3ce5d61c66da2ca4d20c275c34c554144658248450040 6 x
def qaG (x : Nat) : Nat := unpackF 0xffebee7de3cef7cb6c75c34cefaaea6da2cae78a68658248df69e65d61c6d74964554144cf28e24d20c2c70860450040 6 x
def qaH (x : Nat) : Nat := unpackF 0xffebee7de3cef7cb6c75c34cdf69e65d61c6d74964554144efaaea6da2cae78a68658248cf28e24d20c2c70860450040 6 x
def qaI (x : Nat) : Nat := unpackF 0xffe7def7c75cefa6dae78658bee3ceb6c34caea2caa68248df65d6d74554cf24d2c704509e61c69641448e20c2860040 6 x
def qaJ (x : Nat) : Nat := unpackF 0xffe7debee3cef7c75cb6c34cefa6daaea2cae78658a68248df65d69e61c6d74554964144cf24d28e20c2c70450860040 6 x
def qaK (x : Nat) : Nat := unpackF 0xffdfbcef9eb8df5db4cf1cb0bedbacae9aa89e59a48e18a07dd79c6d96985d55944d14903cd38c2c92881c51840c1080 6 x
def qaL (x : Nat) : Nat := unpackF 0xffdfbcef9eb8df5db4cf1cb07dd79c6d96985d55944d1490bedbacae9aa89e59a48e18a03cd38c2c92881c51840c1080 6 x
def qaM (x : Nat) : Nat := unpackF 0xffdfbcef9eb8bedbacae9aa87dd79c6d96983cd38c2c9288df5db4cf1cb09e59a48e18a05d55944d14901c51840c1080 6 x
def qaN (x : Nat) : Nat := unpackF 0xffdfbcef9eb87dd79c6d9698bedbacae9aa83cd38c2c9288df5db4cf1cb05d55944d14909e59a48e18a01c51840c1080 6 x
def qaO (x : Nat) : Nat := unpackF 0xffdfbcdf5db4ef9eb8cf1cb0bedbac9e59a4ae9aa88e18a07dd79c5d55946d96984d14903cd38c1c51842c92880c1080 6 x
def qaP (x : Nat) : Nat := unpackF 0xffdfbcdf5db4ef9eb8cf1cb07dd79c5d55946d96984d1490bedbac9e59a4ae9aa88e18a03cd38c1c51842c92880c1080 6 x
def qaQ (x : Nat) : Nat := unpackF 0xffdfbcdf5db47dd79c5d5594bedbac9e59a43cd38c1c5184ef9eb8cf1cb06d96984d1490ae9aa88e18a02c92880c1080 6 x
def qaR (x : Nat) : Nat := unpackF 0xffdfbcbedbacef9eb8ae9aa8df5db49e59a4cf1cb08e18a07dd79c3cd38c6d96982c92885d55941c51844d14900c1080 6 x
def qaS (x : Nat) : Nat := unpackF 0xffdfbcbedbacdf5db49e59a4ef9eb8ae9aa8cf1cb08e18a07dd79c3cd38c5d55941c51846d96982c92884d14900c1080 6 x
def qaT (x : Nat) : Nat := unpackF 0xffdfbcbedbacdf5db49e59a47dd79c3cd38c5d55941c5184ef9eb8ae9aa8cf1cb08e18a06d96982c92884d14900c1080 6 x
def qaU (x : Nat) : Nat := unpackF 0xffdfbcbedbac7dd79c3cd38cef9eb8ae9aa86d96982c9288df5db49e59a45d55941c5184cf1cb08e18a04d14900c1080 6 x
def qaV (x : Nat) : Nat := unpackF 0xffdfbcbedbac7dd79c3cd38cdf5db49e59a45d55941c5184ef9eb8ae9aa86d96982c9288cf1cb08e18a04d14900c1080 6 x
def qaW (x : Nat) : Nat := unpackF 0xffdfbc7dd79cef9eb86d9698bedbac3cd38cae9aa82c9288df5db45d5594cf1cb04d14909e59a41c51848e18a00c1080 6 x
def qaX (x : Nat) : Nat := unpackF 0xffdfbc7dd79cdf5db45d5594ef9eb86d9698cf1cb04d1490bedbac3cd38c9e59a41c5184ae9aa82c92888e18a00c1080 6 x
def qaY (x : Nat) : Nat := unpackF 0xffdfbc7dd79cbedbac3cd38cef9eb86d9698ae9aa82c9288df5db45d55949e59a41c5184cf1cb04d14908e18a00c1080 6 x
def qaZ (x : Nat) : Nat := unpackF 0xffdfbc7dd79cbedbac3cd38cdf5db45d55949e59a41c5184ef9eb86d9698ae9aa82c9288cf1cb04d14908e18a00c1080 6 x
def qa0 (x : Nat) : Nat := unpackF 0xffdef9df5cf1fbceb8db4cb0bedae99e58e1bacaa89a48a07dd6d95d54d179c6985944903cd2c91c50c138c288184080 6 x
def qa1 (x : Nat) : Nat := unpackF 0xffddf5fbcdb4ef9cf1eb8cb0bed9e5bac9a4ae98e1aa88a07dd5d579c5946d94d16984903cd1c538c1842c90c1288080 6 x
def qa2 (x : Nat) : Nat := unpackF 0xffddf5fbcdb4ef9cf1eb8cb07dd5d579c5946d94d1698490bed9e5bac9a4ae98e1aa88a03cd1c538c1842c90c1288080 6 x
def qa3 (x : Nat) : Nat := unpackF 0xffddf5ef9cf1fbcdb4eb8cb07dd5d56d94d179c594698490bed9e5ae98e1bac9a4aa88a03cd1c52c90c138c184288080 6 x
def qa4 (x : Nat) : Nat := unpackF 0xffddf57dd5d5fbcdb479c594ef9cf16d94d1eb8cb0698490bed9e53cd1c5bac9a438c184ae98e12c90c1aa88a0288080 6 x
def qa5 (x : Nat) : Nat := unpackF 0xffdbed7dd3cdfbcbac79c38cef9ae96d92c9eb8aa8698288df59e55d51c5db49a4594184cf18e14d10c1cb08a0490080 6 x
def qa6 (x : Nat) : Nat := unpackF 0xffd7ddfbc79cdf55d5db4594bed3cdbac38c9e51c59a4184ef96d9eb8698cf14d1cb0490ae92c9aa82888e10c18a0080 6 x
def qa7 (x : Nat) : Nat := unpackF 0xffd7dddf55d5fbc79cdb4594bed3cd9e51c5bac38c9a4184ef96d9cf14d1eb8698cb0490ae92c98e10c1aa82888a0080 6 x
def qa8 (x : Nat) : Nat := unpackF 0xffd7ddbed3cdfbc79cbac38cdf55d59e51c5db45949a4184ef96d9ae92c9eb8698aa8288cf14d18e10c1cb04908a0080 6 x
def qa9 (x : Nat) : Nat := unpackF 0xffbfbaf79f38df3db2d71d307db79a7597185d3592551510bebbaab69b289e39a29619203cb38a3493081c3182141100 6 x
def qba (x : Nat) : Nat := unpackF 0xffbfbaf79f38bebbaab69b287db79a7597183cb38a349308df3db2d71d309e39a29619205d35925515101c3182141100 6 x
def qbb (x : Nat) : Nat := unpackF 0xffbfbadf3db2f79f38d71d30bebbaa9e39a2b69b289619207db79a5d35927597185515103cb38a1c3182349308141100 6 x
def qbc (x : Nat) : Nat := unpackF 0xffbfbabebbaadf3db29e39a2f79f38b69b28d71d309619207db79a3cb38a5d35921c3182759718349308551510141100 6 x
def qbd (x : Nat) : Nat := unpackF 0xffbfbabebbaa7db79a3cb38af79f38b69b28759718349308df3db29e39a25d35921c3182d71d30961920551510141100 6 x
def qbe (x : Nat) : Nat := unpackF 0xffbfbabebbaa7db79a3cb38adf3db29e39a25d35921c3182f79f38b69b28759718349308d71d30961920551510141100 6 x
def qbf (x : Nat) : Nat := unpackF 0xffbfba7db79adf3db25d3592f79f38759718d71d30551510bebbaa3cb38a9e39a21c3182b69b28349308961920141100 6 x
def qbg (x : Nat) : Nat := unpackF 0xffbdf3fbadb2f79d71f38d30beb9e3baa9a2b69961b289207db5d379a5927595517185103cb1c338a182349141308100 6 x
def qbh (x : Nat) : Nat := unpackF 0xffbdf3fbadb2f79d71f38d307db5d379a592759551718510beb9e3baa9a2b69961b289203cb1c338a182349141308100 6 x
def qbi (x : Nat) : Nat := unpackF 0xffbdf3fbadb2beb9e3baa9a27db5d379a5923cb1c338a182f79d71f38d30b69961b28920759551718510349141308100 6 x
def qbj (x : Nat) : Nat := unpackF 0xffbdf3fbadb27db5d379a592beb9e3baa9a23cb1c338a182f79d71f38d30759551718510b69961b28920349141308100 6 x
def qbk (x : Nat) : Nat := unpackF 0xffbdf3f79d71fbadb2f38d30beb9e3b69961baa9a2b289207db5d375955179a5927185103cb1c334914138a182308100 6 x
def qbl (x : Nat) : Nat := unpackF 0xffbdf3f79d71fbadb2f38d307db5d375955179a592718510beb9e3b69961baa9a2b289203cb1c334914138a182308100 6 x
def qbm (x : Nat) : Nat := unpackF 0xffbdf3f79d71beb9e3b699617db5d37595513cb1c3349141fbadb2f38d30baa9a2b2892079a59271851038a182308100 6 x
def qbn (x : Nat) : Nat := unpackF 0xffbdf3beb9e3fbadb2baa9a2f79d71b69961f38d30b289207db5d33cb1c379a59238a182759551349141718510308100 6 x
def qbo (x : Nat) : Nat := unpackF 0xffbdf3beb9e3fbadb2baa9a27db5d33cb1c379a59238a182f79d71b69961f38d30b28920759551349141718510308100 6 x
def qbp (x : Nat) : Nat := unpackF 0xffbdf3beb9e37db5d33cb1c3fbadb2baa9a279a59238a182f79d71b69961759551349141f38d30b28920718510308100 6 x
def qbq (x : Nat) : Nat := unpackF 0xffbdf3beb9e37db5d33cb1c3f79d71b69961759551349141fbadb2baa9a279a59238a182f38d30b28920718510308100 6 x
def qbr (x : Nat) : Nat := unpackF 0xffbdf37db5d3fbadb279a592f79d71759551f38d30718510beb9e33cb1c3baa9a238a182b69961349141b28920308100 6 x
def qbs (x : Nat) : Nat := unpackF 0xffbdf37db5d3f79d71759551beb9e33cb1c3b69961349141fbadb279a592f38d30718510baa9a238a182b28920308100 6 x
def qbt (x : Nat) : Nat := unpackF 0xffbdf37db5d3beb9e33cb1c3f79d71759551b69961349141fbadb279a592baa9a238a182f38d30718510b28920308100 6 x
def qbu (x : Nat) : Nat := unpackF 0xffbbeb7db3cbf79b69759349df39e35d31c3d71961551141fbabaa79a38af38b28718308db29a2592182d30920510100 6 x
def qbv (x : Nat) : Nat := unpackF 0xffb7dbfba79af79759f38718df35d3db2592d71551d30510beb3cbbaa38ab69349b283089e31c39a2182961141920100 6 x
def qbw (x : Nat) : Nat := unpackF 0xffb7dbfba79adf35d3db2592beb3cbbaa38a9e31c39a2182f79759f38718d71551d30510b69349b28308961141920100 6 x
def qbx (x : Nat) : Nat := unpackF 0xffb7dbbeb3cbfba79abaa38adf35d39e31c3db25929a2182f79759b69349f38718b28308d71551961141d30510920100 6 x
def qby (x : Nat) : Nat := unpackF 0xffb7dbbeb3cbdf35d39e31c3fba79abaa38adb25929a2182f79759b69349d71551961141f38718b28308d30510920100 6 x
def qbz (x : Nat) : Nat := unpackF 0xff7fb6f75f34ef3eb2e71e30be7ba6b65b24ae3aa2a61a207d77967557146d36926516103c73863453042c3282241200 6 x
def qbA (x : Nat) : Nat := unpackF 0xff7fb6be7ba6ef3eb2ae3aa2f75f34b65b24e71e30a61a207d77963c73866d36922c3282755714345304651610241200 6 x
def qbB (x : Nat) : Nat := unpackF 0xff7fb67d7796f75f34755714ef3eb26d3692e71e30651610be7ba63c7386b65b24345304ae3aa22c3282a61a20241200 6 x
def qbC (x : Nat) : Nat := unpackF 0xff7fb67d7796be7ba63c7386ef3eb26d3692ae3aa22c3282f75f34755714b65b24345304e71e30651610a61a20241200 6 x
def qbD (x : Nat) : Nat := unpackF 0xff7f75fb6f34ef3e71eb2e307d77557967146d3651692610be7b65ba6b24ae3a61aa2a203c73453863042c3241282200 6 x
def qbE (x : Nat) : Nat := unpackF 0xff7f75ef3e71fb6f34eb2e30be7b65ae3a61ba6b24aa2a207d77556d36517967146926103c73452c3241386304282200 6 x
def qbF (x : Nat) : Nat := unpackF 0xff7f75ef3e717d77556d3651be7b65ae3a613c73452c3241fb6f34eb2e30796714692610ba6b24aa2a20386304282200 6 x
def qbG (x : Nat) : Nat := unpackF 0xff7f757d7755ef3e716d3651fb6f34796714eb2e30692610be7b653c7345ae3a612c3241ba6b24386304aa2a20282200 6 x
def qbH (x : Nat) : Nat := unpackF 0xff7f757d7755ef3e716d3651be7b653c7345ae3a612c3241fb6f34796714eb2e30692610ba6b24386304aa2a20282200 6 x
def qbI (x : Nat) : Nat := unpackF 0xff7f757d7755be7b653c7345ef3e716d3651ae3a612c3241fb6f34796714ba6b24386304eb2e30692610aa2a20282200 6 x
def qbJ (x : Nat) : Nat := unpackF 0xff7ef3fb6eb2f75e71f34e30be7ae3ba6aa2b65a61b24a207d76d37966927556517146103c72c3386282345241304200 6 x
def qbK (x : Nat) : Nat := unpackF 0xff7ef3fb6eb2f75e71f34e307d76d3796692755651714610be7ae3ba6aa2b65a61b24a203c72c3386282345241304200 6 x
def qbL (x : Nat) : Nat := unpackF 0xff7ef3fb6eb2be7ae3ba6aa27d76d37966923c72c3386282f75e71f34e30b65a61b24a20755651714610345241304200 6 x
def qbM (x : Nat) : Nat := unpackF 0xff7ef3f75e71fb6eb2f34e30be7ae3b65a61ba6aa2b24a207d76d37556517966927146103c72c3345241386282304200 6 x
def qbN (x : Nat) : Nat := unpackF 0xff7ef3f75e717d76d3755651be7ae3b65a613c72c3345241fb6eb2f34e30796692714610ba6aa2b24a20386282304200 6 x
def qbO (x : Nat) : Nat := unpackF 0xff7ef3be7ae3fb6eb2ba6aa2f75e71b65a61f34e30b24a207d76d33c72c3796692386282755651345241714610304200 6 x
def qbP (x : Nat) : Nat := unpackF 0xff7ef3be7ae3f75e71b65a617d76d33c72c3755651345241fb6eb2ba6aa2f34e30b24a20796692386282714610304200 6 x
def qbQ (x : Nat) : Nat := unpackF 0xff7ef3be7ae37d76d33c72c3f75e71b65a61755651345241fb6eb2ba6aa2796692386282f34e30b24a20714610304200 6 x
def qbR (x : Nat) : Nat := unpackF 0xff7ef37d76d3fb6eb2796692be7ae33c72c3ba6aa2386282f75e71755651f34e30714610b65a61345241b24a20304200 6 x
def qbS (x : Nat) : Nat := unpackF 0xff7ef37d76d3f75e71755651fb6eb2796692f34e30714610be7ae33c72c3b65a61345241ba6aa2386282b24a20304200 6 x
def qbT (x : Nat) : Nat := unpackF 0xff7ef37d76d3f75e71755651be7ae33c72c3b65a61345241fb6eb2796692f34e30714610ba6aa2386282b24a20304200 6 x
def qbU (x : Nat) : Nat := unpackF 0xff7ef37d76d3be7ae33c72c3fb6eb2796692ba6aa2386282f75e71755651b65a61345241f34e30714610b24a20304200 6 x
def qbV (x : Nat) : Nat := unpackF 0xff7ef37d76d3be7ae33c72c3f75e71755651b65a61345241fb6eb2796692ba6aa2386282f34e30714610b24a20304200 6 x
def qbW (x : Nat) : Nat := unpackF 0xff7be7fb6ba6f75b65f34b24ef3ae3eb2aa2e71a61e30a207d73c77963867553457143046d32c3692282651241610200 6 x
def qbX (x : Nat) : Nat := unpackF 0xff7be7fb6ba6ef3ae3eb2aa27d73c77963866d32c3692282f75b65f34b24e71a61e30a20755345714304651241610200 6 x
def qbY (x : Nat) : Nat := unpackF 0xff7be7f75b65fb6ba6f34b24ef3ae3e71a61eb2aa2e30a207d73c77553457963867143046d32c3651241692282610200 6 x
def qbZ (x : Nat) : Nat := unpackF 0xff7be7ef3ae37d73c76d32c3f75b65e71a61755345651241fb6ba6eb2aa2796386692282f34b24e30a20714304610200 6 x
def qb0 (x : Nat) : Nat := unpackF 0xff7be77d73c7fb6ba6796386ef3ae36d32c3eb2aa2692282f75b65755345f34b24714304e71a61651241e30a20610200 6 x
def qb1 (x : Nat) : Nat := unpackF 0xff7be77d73c7f75b65755345ef3ae36d32c3e71a61651241fb6ba6796386f34b24714304eb2aa2692282e30a20610200 6 x
def qb2 (x : Nat) : Nat := unpackF 0xff7be77d73c7ef3ae36d32c3fb6ba6796386eb2aa2692282f75b65755345e71a61651241f34b24714304e30a20610200 6 x
def qb3 (x : Nat) : Nat := unpackF 0xff77d7f75755ef36d3e71651be73c7b65345ae32c3a61241fb6796f34714eb2692e30610ba6386b24304aa2282a20200 6 x
def qb4 (x : Nat) : Nat := unpackF 0xff77d7be73c7f75755b65345ef36d3ae32c3e71651a61241fb6796ba6386f34714b24304eb2692aa2282e30610a20200 6 x
def qb5 (x : Nat) : Nat := unpackF 0xff77d7be73c7ef36d3ae32c3f75755b65345e71651a61241fb6796ba6386eb2692aa2282f34714b24304e30610a20200 6 x
def qb6 (x : Nat) : Nat := unpackF 0xfeffaef6df2ceebeaae69e28de7da6d65d24ce3ca2c61c207cf78e74d70c6cb68a6496085c75865455044c3482441400 6 x
def qb7 (x : Nat) : Nat := unpackF 0xfeffaef6df2c7cf78e74d70cde7da6d65d245c7586545504eebeaae69e286cb68a649608ce3ca2c61c204c3482441400 6 x
def qb8 (x : Nat) : Nat := unpackF 0xfeffaeeebeaade7da6ce3ca2f6df2ce69e28d65d24c61c207cf78e6cb68a5c75864c348274d70c649608545504441400 6 x
def qb9 (x : Nat) : Nat := unpackF 0xfeffaeeebeaa7cf78e6cb68af6df2ce69e2874d70c649608de7da6ce3ca25c75864c3482d65d24c61c20545504441400 6 x
def qca (x : Nat) : Nat := unpackF 0xfeffaede7da67cf78e5c7586f6df2cd65d2474d70c545504eebeaace3ca26cb68a4c3482e69e28c61c20649608441400 6 x
def qcb (x : Nat) : Nat := unpackF 0xfeffae7cf78ef6df2c74d70ceebeaa6cb68ae69e28649608de7da65c7586d65d24545504ce3ca24c3482c61c20441400 6 x
def qcc (x : Nat) : Nat := unpackF 0xfefeebfaeeaaf6de69f2ce287cf6cb78e68a74d64970c608de7ce3da6ca2d65c61d24c205c74c3586482545441504400 6 x
def qcd (x : Nat) : Nat := unpackF 0xfefde7faeda6f6dd65f2cd247cf5c778e58674d54570c504eebce3eaaca2e69c61e28c206cb4c368a482649441608400 6 x
def qce (x : Nat) : Nat := unpackF 0xfefde7faeda67cf5c778e586eebce3eaaca26cb4c368a482f6dd65f2cd2474d54570c504e69c61e28c20649441608400 6 x
def qcf (x : Nat) : Nat := unpackF 0xfefde7f6dd65faeda6f2cd247cf5c774d54578e58670c504eebce3e69c61eaaca2e28c206cb4c364944168a482608400 6 x
def qcg (x : Nat) : Nat := unpackF 0xfefde7eebce37cf5c76cb4c3faeda6eaaca278e58668a482f6dd65e69c6174d545649441f2cd24e28c2070c504608400 6 x
def qch (x : Nat) : Nat := unpackF 0xfefde77cf5c7eebce36cb4c3f6dd6574d545e69c61649441faeda678e586eaaca268a482f2cd2470c504e28c20608400 6 x
def qci (x : Nat) : Nat := unpackF 0xfef7cffae78ef6d74df2c70ceeb6cbeaa68ae69649e28608de75c7da6586d65545d24504ce34c3ca2482c61441c20400 6 x
def qcj (x : Nat) : Nat := unpackF 0xfef7cffae78ef6d74df2c70cde75c7da6586d65545d24504eeb6cbeaa68ae69649e28608ce34c3ca2482c61441c20400 6 x
def qck (x : Nat) : Nat := unpackF 0xfef7cffae78eeeb6cbeaa68ade75c7da6586ce34c3ca2482f6d74df2c70ce69649e28608d65545d24504c61441c20400 6 x
def qcl (x : Nat) : Nat := unpackF 0xfef7cffae78ede75c7da6586eeb6cbeaa68ace34c3ca2482f6d74df2c70cd65545d24504e69649e28608c61441c20400 6 x
def qcm (x : Nat) : Nat := unpackF 0xfef7cff6d74dfae78ef2c70ceeb6cbe69649eaa68ae28608de75c7d65545da6586d24504ce34c3c61441ca2482c20400 6 x
def qcn (x : Nat) : Nat := unpackF 0xfef7cff6d74deeb6cbe69649de75c7d65545ce34c3c61441fae78ef2c70ceaa68ae28608da6586d24504ca2482c20400 6 x
def qco (x : Nat) : Nat := unpackF 0xfef7cfeeb6cbfae78eeaa68af6d74de69649f2c70ce28608de75c7ce34c3da6586ca2482d65545c61441d24504c20400 6 x
def qcp (x : Nat) : Nat := unpackF 0xfef7cfeeb6cbde75c7ce34c3f6d74de69649d65545c61441fae78eeaa68ada6586ca2482f2c70ce28608d24504c20400 6 x
def qcq (x : Nat) : Nat := unpackF 0xfef7cfde75c7fae78eda6586f6d74dd65545f2c70cd24504eeb6cbce34c3eaa68aca2482e69649c61441e28608c20400 6 x
def qcr (x : Nat) : Nat := unpackF 0xfef7cfde75c7eeb6cbce34c3f6d74dd65545e69649c61441fae78eda6586eaa68aca2482f2c70cd24504e28608c20400 6 x
def qcs (x : Nat) : Nat := unpackF 0xfdff9ef5df1cdd7d96d55d14edbe9ae59e18cd3c92c51c10bcfb8eb4db0c9c7986945904acba8aa49a088c3882841800 6 x
def qct (x : Nat) : Nat := unpackF 0xfdff9ef5df1cbcfb8eb4db0cedbe9ae59e18acba8aa49a08dd7d96d55d149c7986945904cd3c92c51c108c3882841800 6 x
def qcu (x : Nat) : Nat := unpackF 0xfdff9eedbe9add7d96cd3c92f5df1ce59e18d55d14c51c10bcfb8eacba8a9c79868c3882b4db0ca49a08945904841800 6 x
def qcv (x : Nat) : Nat := unpackF 0xfdff9eedbe9abcfb8eacba8af5df1ce59e18b4db0ca49a08dd7d96cd3c929c79868c3882d55d14c51c10945904841800 6 x
def qcw (x : Nat) : Nat := unpackF 0xfdff9edd7d96edbe9acd3c92bcfb8e9c7986acba8a8c3882f5df1cd55d14e59e18c51c10b4db0c945904a49a08841800 6 x
def qcx (x : Nat) : Nat := unpackF 0xfdff9ebcfb8ef5df1cb4db0cdd7d969c7986d55d14945904edbe9aacba8ae59e18a49a08cd3c928c3882c51c10841800 6 x
def qcy (x : Nat) : Nat := unpackF 0xfdff5df9ef1cedbe59e9ae18dd7d55d96d14cd3c51c92c10bcfb4db8eb0cacba49a8aa089c79459869048c3841882800 6 x
def qcz (x : Nat) : Nat := unpackF 0xfdff5df9ef1cbcfb4db8eb0cdd7d55d96d149c7945986904edbe59e9ae18acba49a8aa08cd3c51c92c108c3841882800 6 x
def qcA (x : Nat) : Nat := unpackF 0xfdff5ddd7d55edbe59cd3c51bcfb4d9c7945acba498c3841f9ef1cd96d14e9ae18c92c10b8eb0c986904a8aa08882800 6 x
def qcB (x : Nat) : Nat := unpackF 0xfdff5ddd7d55bcfb4d9c7945f9ef1cd96d14b8eb0c986904edbe59cd3c51acba498c3841e9ae18c92c10a8aa08882800 6 x
def qcC (x : Nat) : Nat := unpackF 0xfdff5dbcfb4df9ef1cb8eb0cedbe59acba49e9ae18a8aa08dd7d559c7945d96d14986904cd3c518c3841c92c10882800 6 x
def qcD (x : Nat) : Nat := unpackF 0xfdfedbf9ee9af5de59f1ce18bcfacbb8ea8ab4da49b0ca08dd7cd3d96c92d55c51d14c109c78c3986882945841904800 6 x
def qcE (x : Nat) : Nat := unpackF 0xfdfedbf9ee9abcfacbb8ea8add7cd3d96c929c78c3986882f5de59f1ce18b4da49b0ca08d55c51d14c10945841904800 6 x
def qcF (x : Nat) : Nat := unpackF 0xfdfedbf5de59f9ee9af1ce18bcfacbb4da49b8ea8ab0ca08dd7cd3d55c51d96c92d14c109c78c3945841986882904800 6 x
def qcG (x : Nat) : Nat := unpackF 0xfdfedbdd7cd3bcfacb9c78c3f9ee9ad96c92b8ea8a986882f5de59d55c51b4da49945841f1ce18d14c10b0ca08904800 6 x
def qcH (x : Nat) : Nat := unpackF 0xfdfedbbcfacbdd7cd39c78c3f5de59b4da49d55c51945841f9ee9ab8ea8ad96c92986882f1ce18b0ca08d14c10904800 6 x
def qcI (x : Nat) : Nat := unpackF 0xfdfdd7f5dd55bcf9c7b4d945edbcd3e59c51acb8c3a49841f9ed96f1cd14b8e986b0c904e9ac92e18c10a8a882a08800 6 x
def qcJ (x : Nat) : Nat := unpackF 0xfdfdd7edbcd3bcf9c7acb8c3f5dd55e59c51b4d945a49841f9ed96e9ac92b8e986a8a882f1cd14e18c10b0c904a08800 6 x
def qcK (x : Nat) : Nat := unpackF 0xfdfbcff9eb8ef5db4df1cb0cedbacbe9aa8ae59a49e18a08dd79c7d96986d55945d14904cd38c3c92882c51841c10800 6 x
def qcL (x : Nat) : Nat := unpackF 0xfdfbcff9eb8ef5db4df1cb0cdd79c7d96986d55945d14904edbacbe9aa8ae59a49e18a08cd38c3c92882c51841c10800 6 x
def qcM (x : Nat) : Nat := unpackF 0xfdfbcff9eb8eedbacbe9aa8add79c7d96986cd38c3c92882f5db4df1cb0ce59a49e18a08d55945d14904c51841c10800 6 x
def qcN (x : Nat) : Nat := unpackF 0xfdfbcff5db4df9eb8ef1cb0cedbacbe59a49e9aa8ae18a08dd79c7d55945d96986d14904cd38c3c51841c92882c10800 6 x
def qcO (x : Nat) : Nat := unpackF 0xfdfbcff5db4ddd79c7d55945edbacbe59a49cd38c3c51841f9eb8ef1cb0cd96986d14904e9aa8ae18a08c92882c10800 6 x
def qcP (x : Nat) : Nat := unpackF 0xfdfbcfedbacbf9eb8ee9aa8af5db4de59a49f1cb0ce18a08dd79c7cd38c3d96986c92882d55945c51841d14904c10800 6 x
def qcQ (x : Nat) : Nat := unpackF 0xfdfbcfedbacbdd79c7cd38c3f5db4de59a49d55945c51841f9eb8ee9aa8ad96986c92882f1cb0ce18a08d14904c10800 6 x
def qcR (x : Nat) : Nat := unpackF 0xfdfbcfdd79c7f5db4dd55945f9eb8ed96986f1cb0cd14904edbacbcd38c3e59a49c51841e9aa8ac92882e18a08c10800 6 x
def qcS (x : Nat) : Nat := unpackF 0xfdfbcfdd79c7edbacbcd38c3f9eb8ed96986e9aa8ac92882f5db4dd55945e59a49c51841f1cb0cd14904e18a08c10800 6 x
def qcT : List (Nat × List Nat × Nat × Nat) := []
def f_0 : Nat → Nat × Nat := unpackForestF 0x7c0 1 5
def l_0 : Nat → Nat → Option Nat := hashLinksTagF (m 0) (s 0) 4 2 (unpackF 0xc0 4) (dagTraceF (m 0) (s 0) 4 f_0)
def qcU (j : Nat) : Nat := 0x0
def qcV (j : Nat) : Bool := dagCheckNodeF (m 0) (g 0) (hintBounds qcT (qcU j)) 2 (dagTraceF (m 0) (s 0) 4 f_0) l_0 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qcW : ∀ j, 0 ≤ j → j < 2 → qcV j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qcX : cert 0 :=
  lowerFull (kb0) (by decide +kernel) qcW

theorem qcY : cert 1 :=
  lowerAlias qae (by decide +kernel) qcX
theorem qcZ : cert 2 :=
  lowerAlias qbK (by decide +kernel) qcX
theorem qc0 : cert 3 :=
  lowerAlias qak (by decide +kernel) qcX
theorem qc1 : cert 4 :=
  lowerAlias qbj (by decide +kernel) qcX
theorem qc2 : cert 5 :=
  lowerAlias qcl (by decide +kernel) qcX
theorem qc3 : cert 6 :=
  lowerAlias qcQ (by decide +kernel) qcX
theorem qc4 : cert 7 :=
  lowerAlias qaf (by decide +kernel) qcX
theorem qc5 : cert 8 :=
  lowerAlias qaj (by decide +kernel) qcX
theorem qc6 : cert 9 :=
  lowerAlias qao (by decide +kernel) qcX
theorem qc7 : cert 10 :=
  lowerAlias qbL (by decide +kernel) qcX
theorem qc8 : cert 11 :=
  lowerAlias qcM (by decide +kernel) qcX
theorem qc9 : cert 12 :=
  lowerAlias qcL (by decide +kernel) qcX
theorem qda : cert 13 :=
  lowerAlias qaQ (by decide +kernel) qcX
theorem qdb : cert 14 :=
  lowerAlias qaX (by decide +kernel) qcX
theorem qdc : cert 15 :=
  lowerAlias qbQ (by decide +kernel) qcX
theorem qdd : cert 16 :=
  lowerAlias qbU (by decide +kernel) qcX
theorem qde : cert 17 :=
  lowerAlias qcS (by decide +kernel) qcX
theorem qdf : cert 18 :=
  lowerAlias qbr (by decide +kernel) qcX
theorem qdg : cert 19 :=
  lowerAlias qcR (by decide +kernel) qcX
theorem qdh : cert 20 :=
  lowerAlias qbS (by decide +kernel) qcX
theorem qdi : cert 21 :=
  lowerAlias qcq (by decide +kernel) qcX
def qdj : List (Nat × List Nat × Nat × Nat) := []
def qdk : Nat → Nat × Nat := unpackForestF 0x70 1 3
def qdl : Nat → Nat → Option Nat := hashLinksTagF (m 22) (s 22) 3 2 (unpackF 0x80 4) (dagTraceF (m 22) (s 22) 3 qdk)
def qdm (j : Nat) : Nat := 0x0
def qdn (j : Nat) : Bool := dagCheckNodeF (m 22) (g 22) (hintBounds qdj (qdm j)) 2 (dagTraceF (m 22) (s 22) 3 qdk) qdl j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdo : ∀ j, 0 ≤ j → j < 2 → qdn j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdp : cert 22 :=
  lowerFull (kb0) (by decide +kernel) qdo

def qdq : List (Nat × List Nat × Nat × Nat) := []
def qdr : Nat → Nat × Nat := unpackForestF 0xf 1 4
def qds : Nat → Nat → Option Nat := hashLinksTagF (m 23) (s 23) 3 2 (unpackF 0x7 4) (dagTraceF (m 23) (s 23) 3 qdr)
def qdt (j : Nat) : Nat := 0x0
def qdu (j : Nat) : Bool := dagCheckNodeF (m 23) (g 23) (hintBounds qdq (qdt j)) 2 (dagTraceF (m 23) (s 23) 3 qdr) qds j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdv : ∀ j, 0 ≤ j → j < 2 → qdu j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdw : cert 23 :=
  lowerFull (kb0) (by decide +kernel) qdv

theorem qdx : cert 24 :=
  lowerAlias qbk (by decide +kernel) qdp
theorem qdy : cert 25 :=
  lowerAlias qbM (by decide +kernel) qdw
def qdz : List (Nat × List Nat × Nat × Nat) := []
def qdA : Nat → Nat × Nat := unpackForestF 0x7 1 3
def qdB : Nat → Nat → Option Nat := hashLinksTagF (m 26) (s 26) 3 2 (unpackF 0x1 4) (dagTraceF (m 26) (s 26) 3 qdA)
def qdC (j : Nat) : Nat := 0x0
def qdD (j : Nat) : Bool := dagCheckNodeF (m 26) (g 26) (hintBounds qdz (qdC j)) 2 (dagTraceF (m 26) (s 26) 3 qdA) qdB j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdE : ∀ j, 0 ≤ j → j < 2 → qdD j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdF : cert 26 :=
  lowerFull (kb0) (by decide +kernel) qdE

theorem qdG : cert 27 :=
  lowerAlias qaO (by decide +kernel) qdF
theorem qdH : cert 28 :=
  lowerAlias qad (by decide +kernel) qdF
def qdI : List (Nat × List Nat × Nat × Nat) := []
def qdJ : Nat → Nat × Nat := unpackForestF 0x70 1 3
def qdK : Nat → Nat → Option Nat := hashLinksTagF (m 29) (s 29) 3 2 (unpackF 0x20 4) (dagTraceF (m 29) (s 29) 3 qdJ)
def qdL (j : Nat) : Nat := 0x0
def qdM (j : Nat) : Bool := dagCheckNodeF (m 29) (g 29) (hintBounds qdI (qdL j)) 2 (dagTraceF (m 29) (s 29) 3 qdJ) qdK j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdN : ∀ j, 0 ≤ j → j < 2 → qdM j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdO : cert 29 :=
  lowerFull (kb0) (by decide +kernel) qdN

theorem qdP : cert 30 :=
  lowerAlias qar (by decide +kernel) qdF
theorem qdQ : cert 31 :=
  lowerAlias qay (by decide +kernel) qdF
theorem qdR : cert 32 :=
  lowerAlias qax (by decide +kernel) qdO
theorem qdS : cert 33 :=
  lowerAlias qaD (by decide +kernel) qdF
theorem qdT : cert 34 :=
  lowerAlias qa0 (by decide +kernel) qdF
def qdU : List (Nat × List Nat × Nat × Nat) := []
def qdV : Nat → Nat × Nat := unpackForestF 0xf 1 4
def qdW : Nat → Nat → Option Nat := hashLinksTagF (m 35) (s 35) 3 2 (unpackF 0x3 4) (dagTraceF (m 35) (s 35) 3 qdV)
def qdX (j : Nat) : Nat := 0x0
def qdY (j : Nat) : Bool := dagCheckNodeF (m 35) (g 35) (hintBounds qdU (qdX j)) 2 (dagTraceF (m 35) (s 35) 3 qdV) qdW j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qdZ : ∀ j, 0 ≤ j → j < 2 → qdY j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qd0 : cert 35 :=
  lowerFull (kb0) (by decide +kernel) qdZ

theorem qd1 : cert 36 :=
  lowerAlias qad (by decide +kernel) qd0
theorem qd2 : cert 37 :=
  lowerAlias qbg (by decide +kernel) qdO
theorem qd3 : cert 38 :=
  lowerAlias qbJ (by decide +kernel) qd0
theorem qd4 : cert 39 :=
  lowerAlias qbM (by decide +kernel) qd0
theorem qd5 : cert 40 :=
  lowerAlias qaj (by decide +kernel) qdw
theorem qd6 : cert 41 :=
  lowerAlias qbQ (by decide +kernel) qdw
theorem qd7 : cert 42 :=
  lowerAlias qaL (by decide +kernel) qdF
theorem qd8 : cert 43 :=
  lowerAlias qae (by decide +kernel) qdF
theorem qd9 : cert 44 :=
  lowerAlias qaa (by decide +kernel) qdO
theorem qea : cert 45 :=
  lowerAlias qas (by decide +kernel) qdF
theorem qeb : cert 46 :=
  lowerAlias qaq (by decide +kernel) qdO
theorem qec : cert 47 :=
  lowerAlias qa3 (by decide +kernel) qdF
theorem qed : cert 48 :=
  lowerAlias qa2 (by decide +kernel) qdO
theorem qee : cert 49 :=
  lowerAlias qbh (by decide +kernel) qdO
theorem qef : cert 50 :=
  lowerAlias qaj (by decide +kernel) qdp
theorem qeg : cert 51 :=
  lowerAlias qcm (by decide +kernel) qdp
theorem qeh : cert 52 :=
  lowerAlias qcN (by decide +kernel) qdw
theorem qei : cert 53 :=
  lowerAlias qah (by decide +kernel) qdF
theorem qej : cert 54 :=
  lowerAlias qaW (by decide +kernel) qdF
theorem qek : cert 55 :=
  lowerAlias qal (by decide +kernel) qdF
theorem qel : cert 56 :=
  lowerAlias qab (by decide +kernel) qdO
theorem qem : cert 57 :=
  lowerAlias qaG (by decide +kernel) qdF
theorem qen : cert 58 :=
  lowerAlias qaJ (by decide +kernel) qdF
theorem qeo : cert 59 :=
  lowerAlias qaI (by decide +kernel) qdO
theorem qep : cert 60 :=
  lowerAlias qa5 (by decide +kernel) qdF
theorem qeq : cert 61 :=
  lowerAlias qci (by decide +kernel) qdO
theorem qer : cert 62 :=
  lowerAlias qaT (by decide +kernel) qdF
theorem qes : cert 63 :=
  lowerAlias qam (by decide +kernel) qdF
theorem qet : cert 64 :=
  lowerAlias qaf (by decide +kernel) qdO
theorem qeu : cert 65 :=
  lowerAlias qaH (by decide +kernel) qdF
theorem qev : cert 66 :=
  lowerAlias qaA (by decide +kernel) qdO
theorem qew : cert 67 :=
  lowerAlias qa8 (by decide +kernel) qdF
theorem qex : cert 68 :=
  lowerAlias qa6 (by decide +kernel) qdO
theorem qey : cert 69 :=
  lowerAlias qcj (by decide +kernel) qdO
theorem qez : cert 70 :=
  lowerAlias qcp (by decide +kernel) qdp
theorem qeA : cert 71 :=
  lowerAlias qbq (by decide +kernel) qdp
theorem qeB : cert 72 :=
  lowerAlias qbo (by decide +kernel) qdF
theorem qeC : cert 73 :=
  lowerAlias qbR (by decide +kernel) qdF
theorem qeD : cert 74 :=
  lowerAlias qbi (by decide +kernel) qdO
theorem qeE : cert 75 :=
  lowerAlias qbx (by decide +kernel) qdF
theorem qeF : cert 76 :=
  lowerAlias qbw (by decide +kernel) qdO
theorem qeG : cert 77 :=
  lowerAlias qb0 (by decide +kernel) qdF
theorem qeH : cert 78 :=
  lowerAlias qbX (by decide +kernel) qdO
theorem qeI : cert 79 :=
  lowerAlias qck (by decide +kernel) qdO
theorem qeJ : cert 80 :=
  lowerAlias qbP (by decide +kernel) qdF
theorem qeK : cert 81 :=
  lowerAlias qbT (by decide +kernel) qdF
theorem qeL : cert 82 :=
  lowerAlias qbs (by decide +kernel) qdF
theorem qeM : cert 83 :=
  lowerAlias qbm (by decide +kernel) qdO
theorem qeN : cert 84 :=
  lowerAlias qbu (by decide +kernel) qdF
theorem qeO : cert 85 :=
  lowerAlias qb1 (by decide +kernel) qdF
theorem qeP : cert 86 :=
  lowerAlias qb4 (by decide +kernel) qdF
theorem qeQ : cert 87 :=
  lowerAlias qb3 (by decide +kernel) qdO
theorem qeR : cert 88 :=
  lowerAlias qcn (by decide +kernel) qdO
def qeS : List (Nat × List Nat × Nat × Nat) := [e 22]
def qeT : Nat → Nat × Nat := unpackForestF 0x41d54f104c83600020a801fa38 3 10
def qeU : Nat → Nat → Option Nat := hashLinksTagF (m 89) (s 89) 4 8 (unpackF 0x39930c5d 4) (dagTraceF (m 89) (s 89) 4 qeT)
def qeV (j : Nat) : Nat := unpackF 0x2 1 j
def qeW (j : Nat) : Bool := dagCheckNodeF (m 89) (g 89) (hintBounds qeS (qeV j)) 8 (dagTraceF (m 89) (s 89) 4 qeT) qeU j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qeX : ∀ j, 0 ≤ j → j < 8 → qeW j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qeY : cert 89 :=
  lowerFull (kc qdp (kb0)) (by decide +kernel) qeX

theorem qeZ : cert 90 :=
  lowerAlias qbk (by decide +kernel) qeY
theorem qe0 : cert 91 :=
  lowerAlias qaj (by decide +kernel) qeY
theorem qe1 : cert 92 :=
  lowerAlias qcm (by decide +kernel) qeY
theorem qe2 : cert 93 :=
  lowerAlias qcp (by decide +kernel) qeY
theorem qe3 : cert 94 :=
  lowerAlias qbq (by decide +kernel) qeY
def qe4 : List (Nat × List Nat × Nat × Nat) := []
def qe5 : Nat → Nat × Nat := unpackForestF 0x3e068f21110c224724d9803ad2d409824000007107938151c9223d05ca10514e491c5ac1d044320691c0a888a3d0a5c98284444fc881f910436e28844d0ea4222a24c9c0b8ab1400c261123f2208f1c8f555264e24422266060d1281e000002203c861308897d484c0507ac28f089a3828168e68400000891f000002205ef212284124c04d7b06800002100c2d0548e04d429507c2a2ac5800000061501422800005d289300b488919124f0506b30095c924579240547b5c17088a79112796498444ed30934c14eb7268440ac2d22110278e24c3e0b19012539280547cd60b1d0121112b8e48ab4170000026026160489e4908811b8b5022296d2d62601a910372226eb44d0b416558342f498980a889a5bd04c2247a4413c1412aa04c4c48a0000089219914c360484450ebd2229a4846250969201416c624c780884c912601ea634e0528400002611ecb024a90583e170881d800006f0684492ddc1e1104b924b8f4151312680000464984c11089a7ad02c4b488984a8000fae8184c46a440cc0c1e0185c030880000239a700000548b0640b2611f5092846248000008923828150529c98d0a8492390449808b1c4a9ec22000004a088a914168261101d000004407c00000284d 8 11
def qe6 : Nat → Nat → Option Nat := hashLinksTagF (m 95) (s 95) 6 192 (unpackF 0x8a5db6d075c7115bd6d5bf0e09e25fcfbe464c10c6cbf1544010710300e85d7f07e0969453ff6b783d79a25e68142cb45606417e0551bd6097c27ab850973019b564089010b0b850bb17a500fa1c378e619920d0d6528039b61179305d100d02 4) (dagTraceF (m 95) (s 95) 6 qe5)
def qe7 (j : Nat) : Nat := 0x0
def qe8 (j : Nat) : Bool := dagCheckNodeF (m 95) (g 95) (hintBounds qe4 (qe7 j)) 192 (dagTraceF (m 95) (s 95) 6 qe5) qe6 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qe9 : ∀ j, 0 ≤ j → j < 192 → qe8 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qfa : cert 95 :=
  lowerFull (kb0) (by decide +kernel) qe9

theorem qfb : cert 96 :=
  lowerAlias qbK (by decide +kernel) qfa
theorem qfc : cert 97 :=
  lowerAlias qac (by decide +kernel) qfa
theorem qfd : cert 98 :=
  lowerAlias qaM (by decide +kernel) qfa
theorem qfe : cert 99 :=
  lowerAlias qcL (by decide +kernel) qfa
theorem qff : cert 100 :=
  lowerAlias qbj (by decide +kernel) qfa
theorem qfg : cert 101 :=
  lowerAlias qbL (by decide +kernel) qfa
theorem qfh : cert 102 :=
  lowerAlias qcM (by decide +kernel) qfa
theorem qfi : cert 103 :=
  lowerAlias qcl (by decide +kernel) qfa
def qfj : List (Nat × List Nat × Nat × Nat) := [e 28, e 30, e 32, e 33]
def qfk : Nat → Nat × Nat := unpackForestF 0x941752462b4a8a359537253400002b46c13648245a4c000f8935963794378c4d513db23553468a4d000000008d4dc23a1034b24dc2460b4894275125c036a44c21340000b04d2a460000c146952729465046534a794cc24ac046894dc236283d 6 10
def qfl : Nat → Nat → Option Nat := hashLinksTagF (m 104) (s 104) 6 48 (unpackF 0x71955a0bbac8da5908b5008fa57f21fd20990cd7725c9cd0 4) (dagTraceF (m 104) (s 104) 6 qfk)
def qfm (j : Nat) : Nat := unpackF 0xf0 4 (unpackF 0xddde60ae978a 1 j)
def qfn (j : Nat) : Bool := dagCheckNodeF (m 104) (g 104) (hintBounds qfj (qfm j)) 48 (dagTraceF (m 104) (s 104) 6 qfk) qfl j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qfo : ∀ j, 0 ≤ j → j < 48 → qfn j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qfp : cert 104 :=
  lowerFull (kc qdH (kc qdP (kc qdR (kc qdS (kb0))))) (by decide +kernel) qfo

theorem qfq : cert 105 :=
  lowerAlias qac (by decide +kernel) qfp
theorem qfr : cert 106 :=
  lowerAlias qbF (by decide +kernel) qfp
def qfs : List (Nat × List Nat × Nat × Nat) := [e 29, e 44, e 56, e 64]
def qft : Nat → Nat × Nat := unpackForestF 0x654e3a41364000001c3ea342a142984c942366421c32000fab400d29a0420000053e0000641910186c3c1c42074195233b411e42a04e882c4630000067421d329f401c4e94331d42a02ea2311e320419383e9413382e0c296542963300009533 6 10
def qfu : Nat → Nat → Option Nat := hashLinksTagF (m 107) (s 107) 6 48 (unpackF 0xe1e0a0a13e42f800900148b220ddd07bbdac5cb3fe7aba03 4) (dagTraceF (m 107) (s 107) 6 qft)
def qfv (j : Nat) : Nat := unpackF 0xf0 4 (unpackF 0x66fa07cbb64d 1 j)
def qfw (j : Nat) : Bool := dagCheckNodeF (m 107) (g 107) (hintBounds qfs (qfv j)) 48 (dagTraceF (m 107) (s 107) 6 qft) qfu j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qfx : ∀ j, 0 ≤ j → j < 48 → qfw j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qfy : cert 107 :=
  lowerFull (kc qdO (kc qd9 (kc qel (kc qet (kb0))))) (by decide +kernel) qfx

theorem qfz : cert 108 :=
  lowerAlias qbg (by decide +kernel) qfy
theorem qfA : cert 109 :=
  lowerAlias qci (by decide +kernel) qfy
def qfB : List (Nat × List Nat × Nat × Nat) := [e 29, e 44, e 46]
def qfC : Nat → Nat × Nat := unpackForestF 0x7c0 1 5
def qfD : Nat → Nat → Option Nat := hashLinksTagF (m 110) (s 110) 6 2 (unpackF 0xb0 4) (dagTraceF (m 110) (s 110) 6 qfC)
def qfE (j : Nat) : Nat := unpackF 0x38 3 j
def qfF (j : Nat) : Bool := dagCheckNodeF (m 110) (g 110) (hintBounds qfB (qfE j)) 2 (dagTraceF (m 110) (s 110) 6 qfC) qfD j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qfG : ∀ j, 0 ≤ j → j < 2 → qfF j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qfH : cert 110 :=
  lowerFull (kc qdO (kc qd9 (kc qeb (kb0)))) (by decide +kernel) qfG

theorem qfI : cert 111 :=
  lowerAlias qbg (by decide +kernel) qfH
theorem qfJ : cert 112 :=
  lowerAlias qci (by decide +kernel) qfH
theorem qfK : cert 113 :=
  lowerAlias qcq (by decide +kernel) qfH
theorem qfL : cert 114 :=
  lowerAlias qaO (by decide +kernel) qfH
theorem qfM : cert 115 :=
  lowerAlias qaQ (by decide +kernel) qfH
theorem qfN : cert 116 :=
  lowerAlias qaX (by decide +kernel) qfH
theorem qfO : cert 117 :=
  lowerAlias qaY (by decide +kernel) qfH
theorem qfP : cert 118 :=
  lowerAlias qbj (by decide +kernel) qfH
theorem qfQ : cert 119 :=
  lowerAlias qbr (by decide +kernel) qfH
theorem qfR : cert 120 :=
  lowerAlias qcl (by decide +kernel) qfH
theorem qfS : cert 121 :=
  lowerAlias qbt (by decide +kernel) qfH
theorem qfT : cert 122 :=
  lowerAlias qcr (by decide +kernel) qfH
theorem qfU : cert 123 :=
  lowerAlias qav (by decide +kernel) qdF
def qfV : List (Nat × List Nat × Nat × Nat) := [e 22, e 46, e 123, e 89]
def qfW : Nat → Nat × Nat := unpackForestF 0x2c9e01fca40002c8e85c 3 10
def qfX : Nat → Nat → Option Nat := hashLinksTagF (m 124) (s 124) 6 6 (unpackF 0x977010 4) (dagTraceF (m 124) (s 124) 6 qfW)
def qfY (j : Nat) : Nat := unpackF 0x5f0020 4 j
def qfZ (j : Nat) : Bool := dagCheckNodeF (m 124) (g 124) (hintBounds qfV (qfY j)) 6 (dagTraceF (m 124) (s 124) 6 qfW) qfX j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qf0 : ∀ j, 0 ≤ j → j < 6 → qfZ j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qf1 : cert 124 :=
  lowerFull (kc qdp (kc qeb (kc qfU (kc qeY (kb0))))) (by decide +kernel) qf0

theorem qf2 : cert 125 :=
  lowerAlias qaj (by decide +kernel) qf1
theorem qf3 : cert 126 :=
  lowerAlias qcQ (by decide +kernel) qf1
theorem qf4 : cert 127 :=
  lowerAlias qbQ (by decide +kernel) qf1
theorem qf5 : cert 128 :=
  lowerAlias qbM (by decide +kernel) qf1
theorem qf6 : cert 129 :=
  lowerAlias qcN (by decide +kernel) qf1
def qf7 : List (Nat × List Nat × Nat × Nat) := [e 29, e 32, e 37]
def qf8 : Nat → Nat × Nat := unpackForestF 0x15100f800 2 9
def qf9 : Nat → Nat → Option Nat := hashLinksTagF (m 130) (s 130) 6 3 (unpackF 0x5b0 4) (dagTraceF (m 130) (s 130) 6 qf8)
def qga (j : Nat) : Nat := unpackF 0x1f8 3 j
def qgb (j : Nat) : Bool := dagCheckNodeF (m 130) (g 130) (hintBounds qf7 (qga j)) 3 (dagTraceF (m 130) (s 130) 6 qf8) qf9 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qgc : ∀ j, 0 ≤ j → j < 3 → qgb j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qgd : cert 130 :=
  lowerFull (kc qdO (kc qdR (kc qd2 (kb0)))) (by decide +kernel) qgc

theorem qge : cert 131 :=
  lowerAlias qaj (by decide +kernel) qgd
theorem qgf : cert 132 :=
  lowerAlias qbQ (by decide +kernel) qgd
def qgg : List (Nat × List Nat × Nat × Nat) := [e 22, e 29, e 37]
def qgh : Nat → Nat × Nat := unpackForestF 0x7c0 1 5
def qgi : Nat → Nat → Option Nat := hashLinksTagF (m 133) (s 133) 6 2 (unpackF 0x0 4) (dagTraceF (m 133) (s 133) 6 qgh)
def qgj (j : Nat) : Nat := unpackF 0x38 3 j
def qgk (j : Nat) : Bool := dagCheckNodeF (m 133) (g 133) (hintBounds qgg (qgj j)) 2 (dagTraceF (m 133) (s 133) 6 qgh) qgi j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qgl : ∀ j, 0 ≤ j → j < 2 → qgk j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qgm : cert 133 :=
  lowerFull (kc qdp (kc qdO (kc qd2 (kb0)))) (by decide +kernel) qgl

theorem qgn : cert 134 :=
  lowerAlias qaj (by decide +kernel) qgm
theorem qgo : cert 135 :=
  lowerAlias qbq (by decide +kernel) qgm
def qgp : List (Nat × List Nat × Nat × Nat) := [e 29, e 46]
def qgq : Nat → Nat × Nat := unpackForestF 0x7c0 1 5
def qgr : Nat → Nat → Option Nat := hashLinksTagF (m 136) (s 136) 6 2 (unpackF 0x70 4) (dagTraceF (m 136) (s 136) 6 qgq)
def qgs (j : Nat) : Nat := unpackF 0xc 2 j
def qgt (j : Nat) : Bool := dagCheckNodeF (m 136) (g 136) (hintBounds qgp (qgs j)) 2 (dagTraceF (m 136) (s 136) 6 qgq) qgr j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qgu : ∀ j, 0 ≤ j → j < 2 → qgt j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qgv : cert 136 :=
  lowerFull (kc qdO (kc qeb (kb0))) (by decide +kernel) qgu

theorem qgw : cert 137 :=
  lowerAlias qay (by decide +kernel) qgv
theorem qgx : cert 138 :=
  lowerAlias qbg (by decide +kernel) qgv
theorem qgy : cert 139 :=
  lowerAlias qai (by decide +kernel) qgv
theorem qgz : cert 140 :=
  lowerAlias qaz (by decide +kernel) qgv
theorem qgA : cert 141 :=
  lowerAlias qaj (by decide +kernel) qgv
theorem qgB : cert 142 :=
  lowerAlias qak (by decide +kernel) qgv
theorem qgC : cert 143 :=
  lowerAlias qau (by decide +kernel) qgv
theorem qgD : cert 144 :=
  lowerAlias qao (by decide +kernel) qgv
theorem qgE : cert 145 :=
  lowerAlias qaH (by decide +kernel) qgv
theorem qgF : cert 146 :=
  lowerAlias qaO (by decide +kernel) qgv
theorem qgG : cert 147 :=
  lowerAlias qbz (by decide +kernel) qgv
theorem qgH : cert 148 :=
  lowerAlias qbM (by decide +kernel) qgv
theorem qgI : cert 149 :=
  lowerAlias qaX (by decide +kernel) qgv
theorem qgJ : cert 150 :=
  lowerAlias qa4 (by decide +kernel) qgv
theorem qgK : cert 151 :=
  lowerAlias qaY (by decide +kernel) qgv
theorem qgL : cert 152 :=
  lowerAlias qct (by decide +kernel) qgv
theorem qgM : cert 153 :=
  lowerAlias qbf (by decide +kernel) qgv
theorem qgN : cert 154 :=
  lowerAlias qbr (by decide +kernel) qgv
theorem qgO : cert 155 :=
  lowerAlias qbt (by decide +kernel) qgv
theorem qgP : cert 156 :=
  lowerAlias qcv (by decide +kernel) qgv
theorem qgQ : cert 157 :=
  lowerAlias qbA (by decide +kernel) qgv
theorem qgR : cert 158 :=
  lowerAlias qbQ (by decide +kernel) qgv
theorem qgS : cert 159 :=
  lowerAlias qbG (by decide +kernel) qgv
theorem qgT : cert 160 :=
  lowerAlias qbS (by decide +kernel) qgv
theorem qgU : cert 161 :=
  lowerAlias qbU (by decide +kernel) qgv
theorem qgV : cert 162 :=
  lowerAlias qb2 (by decide +kernel) qgv
theorem qgW : cert 163 :=
  lowerAlias qca (by decide +kernel) qgv
theorem qgX : cert 164 :=
  lowerAlias qcB (by decide +kernel) qgv
theorem qgY : cert 165 :=
  lowerAlias qcG (by decide +kernel) qgv
theorem qgZ : cert 166 :=
  lowerAlias qcA (by decide +kernel) qd0
def qg0 : List (Nat × List Nat × Nat × Nat) := [e 36, e 48, e 166]
def qg1 : Nat → Nat × Nat := unpackForestF 0x1c43a1c3170000a44c1a007f877f43f1f70cfe9e000 3 10
def qg2 : Nat → Nat → Option Nat := hashLinksTagF (m 167) (s 167) 6 13 (unpackF 0xc1b01109bd630 4) (dagTraceF (m 167) (s 167) 6 qg1)
def qg3 (j : Nat) : Nat := unpackF 0x10001d1510 3 j
def qg4 (j : Nat) : Bool := dagCheckNodeF (m 167) (g 167) (hintBounds qg0 (qg3 j)) 13 (dagTraceF (m 167) (s 167) 6 qg1) qg2 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qg5 : ∀ j, 0 ≤ j → j < 13 → qg4 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qg6 : cert 167 :=
  lowerFull (kc qd1 (kc qed (kc qgZ (kb0)))) (by decide +kernel) qg5

theorem qg7 : cert 168 :=
  lowerAlias qaj (by decide +kernel) qg6
theorem qg8 : cert 169 :=
  lowerAlias qbM (by decide +kernel) qg6
theorem qg9 : cert 170 :=
  lowerAlias qat (by decide +kernel) qg6
theorem qha : cert 171 :=
  lowerAlias qbY (by decide +kernel) qg6
theorem qhb : cert 172 :=
  lowerAlias qaC (by decide +kernel) qg6
def qhc : List (Nat × List Nat × Nat × Nat) := []
def qhd : Nat → Nat × Nat := unpackForestF 0x1e5314066a02b509fa88ee2849182c5099800022858a13b0000000014466c134800a334d0f080a137460c2808dd2491834500fc04d15c80e9285017a80dc5c68e82400079d490d8480000511fa84acd850d44000002809d446ea013501fa84be3049183c261a2b5000000ad4c58942806d5c98a03b50939e1320278d640261e2848dac990018460a1e5018278b124741400001a898a017 7 10
def qhe : Nat → Nat → Option Nat := hashLinksTagF (m 173) (s 173) 5 71 (unpackF 0x3480c4950bb001009cca5a0cd52eab64c00e0e4023b52d3ff0b7f053a2915ca5cee8099 4) (dagTraceF (m 173) (s 173) 5 qhd)
def qhf (j : Nat) : Nat := 0x0
def qhg (j : Nat) : Bool := dagCheckNodeF (m 173) (g 173) (hintBounds qhc (qhf j)) 71 (dagTraceF (m 173) (s 173) 5 qhd) qhe j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qhh : ∀ j, 0 ≤ j → j < 71 → qhg j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qhi : cert 173 :=
  lowerFull (kb0) (by decide +kernel) qhh

theorem qhj : cert 174 :=
  lowerAlias qau (by decide +kernel) qhi
def qhk : List (Nat × List Nat × Nat × Nat) := [e 26, e 31, e 46, e 174]
def qhl : Nat → Nat × Nat := unpackForestF 0x13471036000073551a56112b595069519156114b124700001c56915a93567136101e6b45ba5d6b5d1237001f1c5a 5 11
def qhm : Nat → Nat → Option Nat := hashLinksTagF (m 175) (s 175) 7 24 (unpackF 0xe05309c8670a87031bfb3f 4) (dagTraceF (m 175) (s 175) 7 qhl)
def qhn (j : Nat) : Nat := unpackF 0x7702170907f0d91072097f0 4 j
def qho (j : Nat) : Bool := dagCheckNodeF (m 175) (g 175) (hintBounds qhk (qhn j)) 24 (dagTraceF (m 175) (s 175) 7 qhl) qhm j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qhp : ∀ j, 0 ≤ j → j < 24 → qho j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qhq : cert 175 :=
  lowerFull (kc qdF (kc qdQ (kc qeb (kc qhj (kb0))))) (by decide +kernel) qhp

theorem qhr : cert 176 :=
  lowerAlias qaj (by decide +kernel) qhq
theorem qhs : cert 177 :=
  lowerAlias qaO (by decide +kernel) qhq
theorem qht : cert 178 :=
  lowerAlias qaY (by decide +kernel) qhq
theorem qhu : cert 179 :=
  lowerAlias qbt (by decide +kernel) qhq
theorem qhv : cert 180 :=
  lowerAlias qbQ (by decide +kernel) qhq
theorem qhw : cert 181 :=
  lowerAlias qaJ (by decide +kernel) qgv
theorem qhx : cert 182 :=
  lowerAlias qci (by decide +kernel) qgv
theorem qhy : cert 183 :=
  lowerAlias qcN (by decide +kernel) qgv
theorem qhz : cert 184 :=
  lowerAlias qcJ (by decide +kernel) qgv
theorem qhA : cert 185 :=
  lowerAlias qcQ (by decide +kernel) qgv
theorem qhB : cert 186 :=
  lowerAlias qb5 (by decide +kernel) qgv
theorem qhC : cert 187 :=
  lowerAlias qcq (by decide +kernel) qgv
theorem qhD : cert 188 :=
  lowerAlias qcR (by decide +kernel) qgv
theorem qhE : cert 189 :=
  lowerAlias qcS (by decide +kernel) qgv
theorem qhF : cert 190 :=
  lowerAlias qcr (by decide +kernel) qgv
def qhG : List (Nat × List Nat × Nat × Nat) := []
def qhH : Nat → Nat × Nat := unpackForestF 0x3a0f 1 6
def qhI : Nat → Nat → Option Nat := hashLinksTagF (m 191) (s 191) 3 3 (unpackF 0x21 4) (dagTraceF (m 191) (s 191) 3 qhH)
def qhJ (j : Nat) : Nat := 0x0
def qhK (j : Nat) : Bool := dagCheckNodeF (m 191) (g 191) (hintBounds qhG (qhJ j)) 3 (dagTraceF (m 191) (s 191) 3 qhH) qhI j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qhL : ∀ j, 0 ≤ j → j < 3 → qhK j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qhM : cert 191 :=
  lowerFull (kb0) (by decide +kernel) qhL

def qhN : List (Nat × List Nat × Nat × Nat) := []
def qhO : Nat → Nat × Nat := unpackForestF 0x3f9a000 2 9
def qhP : Nat → Nat → Option Nat := hashLinksTagF (m 192) (s 192) 3 3 (unpackF 0x6a0 4) (dagTraceF (m 192) (s 192) 3 qhO)
def qhQ (j : Nat) : Nat := 0x0
def qhR (j : Nat) : Bool := dagCheckNodeF (m 192) (g 192) (hintBounds qhN (qhQ j)) 3 (dagTraceF (m 192) (s 192) 3 qhO) qhP j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qhS : ∀ j, 0 ≤ j → j < 3 → qhR j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qhT : cert 192 :=
  lowerFull (kb0) (by decide +kernel) qhS

theorem qhU : cert 193 :=
  lowerAlias qbc (by decide +kernel) qhT
theorem qhV : cert 194 :=
  lowerAlias qac (by decide +kernel) qhM
def qhW : List (Nat × List Nat × Nat × Nat) := [e 38, e 46, e 191, e 193, e 194]
def qhX : Nat → Nat × Nat := unpackForestF 0x8e338e430000001f26427939000000008c4e64443c3f3c3b3c373c234a426a4026324842241500008c2e3c338f4b8c2c8e4b00001540794900008d2e4a324a4a3c2f781e3e3b484e40347941 6 10
def qhY : Nat → Nat → Option Nat := hashLinksTagF (m 195) (s 195) 6 38 (unpackF 0xab0cfd00712c2261bfe05dfaa0dd04c16602ee 4) (dagTraceF (m 195) (s 195) 6 qhX)
def qhZ (j : Nat) : Nat := unpackF 0x3b06d0000040000e8c00001027817c40000030086000800 5 j
def qh0 (j : Nat) : Bool := dagCheckNodeF (m 195) (g 195) (hintBounds qhW (qhZ j)) 38 (dagTraceF (m 195) (s 195) 6 qhX) qhY j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qh1 : ∀ j, 0 ≤ j → j < 38 → qh0 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qh2 : cert 195 :=
  lowerFull (kc qd3 (kc qeb (kc qhM (kc qhU (kc qhV (kb0)))))) (by decide +kernel) qh1

theorem qh3 : cert 196 :=
  lowerAlias qbM (by decide +kernel) qh2
theorem qh4 : cert 197 :=
  lowerAlias qac (by decide +kernel) qh2
theorem qh5 : cert 198 :=
  lowerAlias qai (by decide +kernel) qh2
theorem qh6 : cert 199 :=
  lowerAlias qaj (by decide +kernel) qh2
theorem qh7 : cert 200 :=
  lowerAlias qcN (by decide +kernel) qh2
theorem qh8 : cert 201 :=
  lowerAlias qcP (by decide +kernel) qh2
theorem qh9 : cert 202 :=
  lowerAlias qbO (by decide +kernel) qh2
theorem qia : cert 203 :=
  lowerAlias qbN (by decide +kernel) qh2
theorem qib : cert 204 :=
  lowerAlias qcO (by decide +kernel) qh2
theorem qic : cert 205 :=
  lowerAlias qcQ (by decide +kernel) qh2
theorem qid : cert 206 :=
  lowerAlias qbQ (by decide +kernel) qh2
theorem qie : cert 207 :=
  lowerAlias qan (by decide +kernel) qd0
def qif : List (Nat × List Nat × Nat × Nat) := [e 43, e 44, e 48, e 51, e 207]
def qig : Nat → Nat × Nat := unpackForestF 0x107e83741dd90003e000 3 10
def qih : Nat → Nat → Option Nat := hashLinksTagF (m 208) (s 208) 6 6 (unpackF 0x8860e0 4) (dagTraceF (m 208) (s 208) 6 qig)
def qii (j : Nat) : Nat := unpackF 0xf002e0 5 j
def qij (j : Nat) : Bool := dagCheckNodeF (m 208) (g 208) (hintBounds qif (qii j)) 6 (dagTraceF (m 208) (s 208) 6 qig) qih j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qik : ∀ j, 0 ≤ j → j < 6 → qij j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qil : cert 208 :=
  lowerFull (kc qd8 (kc qd9 (kc qed (kc qeg (kc qie (kb0)))))) (by decide +kernel) qik

theorem qim : cert 209 :=
  lowerAlias qaj (by decide +kernel) qil
theorem qin : cert 210 :=
  lowerAlias qbQ (by decide +kernel) qil
theorem qio : cert 211 :=
  lowerAlias qac (by decide +kernel) qgv
theorem qip : cert 212 :=
  lowerAlias qae (by decide +kernel) qgv
theorem qiq : cert 213 :=
  lowerAlias qas (by decide +kernel) qgv
theorem qir : cert 214 :=
  lowerAlias qbD (by decide +kernel) qgv
theorem qis : cert 215 :=
  lowerAlias qbK (by decide +kernel) qgv
theorem qit : cert 216 :=
  lowerAlias qaf (by decide +kernel) qgv
theorem qiu : cert 217 :=
  lowerAlias qaE (by decide +kernel) qgv
theorem qiv : cert 218 :=
  lowerAlias qcz (by decide +kernel) qgv
theorem qiw : cert 219 :=
  lowerAlias qcL (by decide +kernel) qgv
theorem qix : cert 220 :=
  lowerAlias qbj (by decide +kernel) qgv
theorem qiy : cert 221 :=
  lowerAlias qbw (by decide +kernel) qgv
theorem qiz : cert 222 :=
  lowerAlias qbL (by decide +kernel) qgv
theorem qiA : cert 223 :=
  lowerAlias qcE (by decide +kernel) qgv
theorem qiB : cert 224 :=
  lowerAlias qbX (by decide +kernel) qgv
theorem qiC : cert 225 :=
  lowerAlias qce (by decide +kernel) qgv
theorem qiD : cert 226 :=
  lowerAlias qcl (by decide +kernel) qgv
theorem qiE : cert 227 :=
  lowerAlias qcM (by decide +kernel) qgv
theorem qiF : cert 228 :=
  lowerAlias qaQ (by decide +kernel) qgv
theorem qiG : cert 229 :=
  lowerAlias qa7 (by decide +kernel) qgv
theorem qiH : cert 230 :=
  lowerAlias qbN (by decide +kernel) qgv
theorem qiI : cert 231 :=
  lowerAlias qcI (by decide +kernel) qgv
theorem qiJ : cert 232 :=
  lowerAlias qcQ (by decide +kernel) qil
theorem qiK : cert 233 :=
  lowerAlias qbM (by decide +kernel) qil
theorem qiL : cert 234 :=
  lowerAlias qcN (by decide +kernel) qil
def qiM : List (Nat × List Nat × Nat × Nat) := []
def qiN : Nat → Nat × Nat := unpackForestF 0x3c00728 2 9
def qiO : Nat → Nat → Option Nat := hashLinksTagF (m 235) (s 235) 3 3 (unpackF 0x10b 4) (dagTraceF (m 235) (s 235) 3 qiN)
def qiP (j : Nat) : Nat := 0x0
def qiQ (j : Nat) : Bool := dagCheckNodeF (m 235) (g 235) (hintBounds qiM (qiP j)) 3 (dagTraceF (m 235) (s 235) 3 qiN) qiO j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qiR : ∀ j, 0 ≤ j → j < 3 → qiQ j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qiS : cert 235 :=
  lowerFull (kb0) (by decide +kernel) qiR

theorem qiT : cert 236 :=
  lowerAlias qaj (by decide +kernel) qiS
def qiU : List (Nat × List Nat × Nat × Nat) := [e 30, e 40, e 45, e 46, e 236]
def qiV : Nat → Nat × Nat := unpackForestF 0x141399a18000603d8939c9f3143625200029193932649c00030943133003e44f2a2661328273a4a29256025c284c52d9a5d042 5 10
def qiW : Nat → Nat → Option Nat := hashLinksTagF (m 237) (s 237) 6 27 (unpackF 0x6d024ccc083701edb07f5df35c8 4) (dagTraceF (m 237) (s 237) 6 qiV)
def qiX (j : Nat) : Nat := unpackF 0x77e0 5 (unpackF 0x2481828a6a0a2a 2 j)
def qiY (j : Nat) : Bool := dagCheckNodeF (m 237) (g 237) (hintBounds qiU (qiX j)) 27 (dagTraceF (m 237) (s 237) 6 qiV) qiW j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qiZ : ∀ j, 0 ≤ j → j < 27 → qiY j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qi0 : cert 237 :=
  lowerFull (kc qdP (kc qd5 (kc qea (kc qeb (kc qiT (kb0)))))) (by decide +kernel) qiZ

theorem qi1 : cert 238 :=
  lowerAlias qbM (by decide +kernel) qi0
theorem qi2 : cert 239 :=
  lowerAlias qaj (by decide +kernel) qi0
theorem qi3 : cert 240 :=
  lowerAlias qcN (by decide +kernel) qi0
theorem qi4 : cert 241 :=
  lowerAlias qcQ (by decide +kernel) qi0
theorem qi5 : cert 242 :=
  lowerAlias qbQ (by decide +kernel) qi0
def qi6 : List (Nat × List Nat × Nat × Nat) := [e 30, e 46, e 123]
def qi7 : Nat → Nat × Nat := unpackForestF 0x24497d0f9387d2e64174cdc4e752c01f750e64965300000002441 4 10
def qi8 : Nat → Nat → Option Nat := hashLinksTagF (m 243) (s 243) 6 15 (unpackF 0x4340fb5b6cc5004 4) (dagTraceF (m 243) (s 243) 6 qi7)
def qi9 (j : Nat) : Nat := unpackF 0x3962fdf8200 3 j
def qja (j : Nat) : Bool := dagCheckNodeF (m 243) (g 243) (hintBounds qi6 (qi9 j)) 15 (dagTraceF (m 243) (s 243) 6 qi7) qi8 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjb : ∀ j, 0 ≤ j → j < 15 → qja j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjc : cert 243 :=
  lowerFull (kc qdP (kc qeb (kc qfU (kb0)))) (by decide +kernel) qjb

theorem qjd : cert 244 :=
  lowerAlias qai (by decide +kernel) qjc
theorem qje : cert 245 :=
  lowerAlias qbM (by decide +kernel) qjc
theorem qjf : cert 246 :=
  lowerAlias qcN (by decide +kernel) qjc
theorem qjg : cert 247 :=
  lowerAlias qcP (by decide +kernel) qjc
theorem qjh : cert 248 :=
  lowerAlias qbO (by decide +kernel) qjc
def qji : List (Nat × List Nat × Nat × Nat) := [e 22, e 30, e 34, e 37, e 38, e 39, e 51, e 53, e 54, e 56]
def qjj : Nat → Nat × Nat := unpackForestF 0x3f 1 6
def qjk : Nat → Nat → Option Nat := hashLinksTagF (m 249) (s 249) 7 2 (unpackF 0x2 4) (dagTraceF (m 249) (s 249) 7 qjj)
def qjl (j : Nat) : Nat := unpackF 0x3ff 10 j
def qjm (j : Nat) : Bool := dagCheckNodeF (m 249) (g 249) (hintBounds qji (qjl j)) 2 (dagTraceF (m 249) (s 249) 7 qjj) qjk j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjn : ∀ j, 0 ≤ j → j < 2 → qjm j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjo : cert 249 :=
  lowerFull (kc qdp (kc qdP (kc qdT (kc qd2 (kc qd3 (kc qd4 (kc qeg (kc qei (kc qej (kc qel (kb0))))))))))) (by decide +kernel) qjn

theorem qjp : cert 250 :=
  lowerAlias qaj (by decide +kernel) qjo
theorem qjq : cert 251 :=
  lowerAlias qbQ (by decide +kernel) qjo
theorem qjr : cert 252 :=
  lowerAlias qbM (by decide +kernel) qjo
theorem qjs : cert 253 :=
  lowerAlias qcN (by decide +kernel) qjo
theorem qjt : cert 254 :=
  lowerAlias qcQ (by decide +kernel) qjo
theorem qju : cert 255 :=
  lowerAlias qbW (by decide +kernel) qd0
def qjv : List (Nat × List Nat × Nat × Nat) := [e 27, e 29, e 32, e 38, e 255, e 191]
def qjw : Nat → Nat × Nat := unpackForestF 0xa22d914ca801f22a0000ea9427 3 10
def qjx : Nat → Nat → Option Nat := hashLinksTagF (m 256) (s 256) 6 8 (unpackF 0x929860c8 4) (dagTraceF (m 256) (s 256) 6 qjw)
def qjy (j : Nat) : Nat := unpackF 0x5cf11f1000ac 6 j
def qjz (j : Nat) : Bool := dagCheckNodeF (m 256) (g 256) (hintBounds qjv (qjy j)) 8 (dagTraceF (m 256) (s 256) 6 qjw) qjx j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjA : ∀ j, 0 ≤ j → j < 8 → qjz j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjB : cert 256 :=
  lowerFull (kc qdG (kc qdO (kc qdR (kc qd3 (kc qju (kc qhM (kb0))))))) (by decide +kernel) qjA

theorem qjC : cert 257 :=
  lowerAlias qbM (by decide +kernel) qjB
theorem qjD : cert 258 :=
  lowerAlias qac (by decide +kernel) qjB
theorem qjE : cert 259 :=
  lowerAlias qcN (by decide +kernel) qjB
theorem qjF : cert 260 :=
  lowerAlias qbN (by decide +kernel) qjB
theorem qjG : cert 261 :=
  lowerAlias qcO (by decide +kernel) qjB
def qjH : List (Nat × List Nat × Nat × Nat) := []
def qjI : Nat → Nat × Nat := unpackForestF 0xf 1 4
def qjJ : Nat → Nat → Option Nat := hashLinksTagF (m 262) (s 262) 3 2 (unpackF 0xa 4) (dagTraceF (m 262) (s 262) 3 qjI)
def qjK (j : Nat) : Nat := 0x0
def qjL (j : Nat) : Bool := dagCheckNodeF (m 262) (g 262) (hintBounds qjH (qjK j)) 2 (dagTraceF (m 262) (s 262) 3 qjI) qjJ j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjM : ∀ j, 0 ≤ j → j < 2 → qjL j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjN : cert 262 :=
  lowerFull (kb0) (by decide +kernel) qjM

theorem qjO : cert 263 :=
  lowerAlias qbQ (by decide +kernel) qjN
def qjP : List (Nat × List Nat × Nat × Nat) := [e 29, e 44, e 48, e 56, e 64, e 68, e 263, e 107]
def qjQ : Nat → Nat × Nat := unpackForestF 0x1689e4882ea649e6648ebc120284c914761b141491d80000574a0ec8cd29ac0a24c212b8744b87ca635b4077474a40bdd82a37054000007c0ac59a1d1034000005a150a5ac0b0437125eee8da881c14b48a6286289018e2854c581d4842e07ce42a2903b33498000006cae312423e05ea40acce2c35b50af4c8000022c1748a33000004c48dd91d9994c982682c8f8a5a126b58290784853816344282463280ec0b94819d312b1609e0000188a72903f680a906550f811d312f140806649c00000b34f610844a0d0000018568192736e590dc98a901f57ad06a50498979424e854c80e4a45c9da913f2a6b0664acd1a029233b24a860540000f9234e000001b1a05da7931270000036590f8138fc50b72b8160d0000020944b729800001c495b0b4f096d04c4aca5a02912ba749cc4509489da901ba629ea409ca4183094ea624ea40dc162835d683325e609700000290231702e2e4ddaca8291275225ec290ccca048a3f52247304f2202e53123148b06e50e9921a9017b74a0e248e6da02923f33282a44cc90aa5bd685226e0000110a02923700000d6da025a83b2370d098ec8fc000038927140986ed08d1a848a372a680a404ccd2008941 8 11
def qjR : Nat → Nat → Option Nat := hashLinksTagF (m 264) (s 264) 8 186 (unpackF 0x89cb9a13603e5c5af4443009e108998b26d1fa336490a7bda570be0388103aba06d7d0802596588a0c610123e6dd90300770ed386501ab0fbefd0b90635ef69a65d66c8369eb00085242ae1d885d3158a2f5fde0ec0944bf0fd4c53cc2 4) (dagTraceF (m 264) (s 264) 8 qjQ)
def qjS (j : Nat) : Nat := unpackF 0xbf7f00 8 (unpackF 0x515585111540015511055451545151450180145514055114512491505404505565561525655815551658115515125 2 j)
def qjT (j : Nat) : Bool := dagCheckNodeF (m 264) (g 264) (hintBounds qjP (qjS j)) 186 (dagTraceF (m 264) (s 264) 8 qjQ) qjR j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjU : ∀ j, 0 ≤ j → j < 186 → qjT j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qjV : cert 264 :=
  lowerFull (kc qdO (kc qd9 (kc qed (kc qel (kc qet (kc qex (kc qjO (kc qfy (kb0))))))))) (by decide +kernel) qjU

theorem qjW : cert 265 :=
  lowerAlias qbM (by decide +kernel) qjV
theorem qjX : cert 266 :=
  lowerAlias qcN (by decide +kernel) qjV
theorem qjY : cert 267 :=
  lowerAlias qai (by decide +kernel) qhM
def qjZ : List (Nat × List Nat × Nat × Nat) := [e 27, e 29, e 30, e 32, e 191, e 267]
def qj0 : Nat → Nat × Nat := unpackForestF 0x40ac4d906e93600fb4d206c000 4 9
def qj1 : Nat → Nat → Option Nat := hashLinksTagF (m 268) (s 268) 6 8 (unpackF 0xae7c60e0 4) (dagTraceF (m 268) (s 268) 6 qj0)
def qj2 (j : Nat) : Nat := unpackF 0xbc675fbc8200 6 j
def qj3 (j : Nat) : Bool := dagCheckNodeF (m 268) (g 268) (hintBounds qjZ (qj2 j)) 8 (dagTraceF (m 268) (s 268) 6 qj0) qj1 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qj4 : ∀ j, 0 ≤ j → j < 8 → qj3 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qj5 : cert 268 :=
  lowerFull (kc qdG (kc qdO (kc qdP (kc qdR (kc qhM (kc qjY (kb0))))))) (by decide +kernel) qj4

theorem qj6 : cert 269 :=
  lowerAlias qai (by decide +kernel) qj5
theorem qj7 : cert 270 :=
  lowerAlias qbO (by decide +kernel) qj5
theorem qj8 : cert 271 :=
  lowerAlias qac (by decide +kernel) qj5
theorem qj9 : cert 272 :=
  lowerAlias qcP (by decide +kernel) qj5
theorem qka : cert 273 :=
  lowerAlias qbN (by decide +kernel) qj5
theorem qkb : cert 274 :=
  lowerAlias qcO (by decide +kernel) qj5
theorem qkc : cert 275 :=
  lowerAlias qbk (by decide +kernel) qhM
theorem qkd : cert 276 :=
  lowerAlias qbM (by decide +kernel) qhM
def qke : List (Nat × List Nat × Nat × Nat) := []
def qkf : Nat → Nat × Nat := unpackForestF 0x741f00ec 2 6
def qkg : Nat → Nat → Option Nat := hashLinksTagF (m 277) (s 277) 4 4 (unpackF 0xdb05 4) (dagTraceF (m 277) (s 277) 4 qkf)
def qkh (j : Nat) : Nat := 0x0
def qki (j : Nat) : Bool := dagCheckNodeF (m 277) (g 277) (hintBounds qke (qkh j)) 4 (dagTraceF (m 277) (s 277) 4 qkf) qkg j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkj : ∀ j, 0 ≤ j → j < 4 → qki j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkk : cert 277 :=
  lowerFull (kb0) (by decide +kernel) qkj

theorem qkl : cert 278 :=
  lowerAlias qaS (by decide +kernel) qkk
theorem qkm : cert 279 :=
  lowerAlias qaR (by decide +kernel) qkk
def qkn : List (Nat × List Nat × Nat × Nat) := [e 24, e 26, e 28, e 29, e 35, e 36, e 275, e 276, e 278, e 279, e 90]
def qko : Nat → Nat × Nat := unpackForestF 0x1d3aac44483c9c3c9d3c552da4445417a43a8238563a9e3ca12a5433553700001d3610181c3600000000a6360000a63aa844001f1c451c3a5533043c843c8c34a4360a38042c183ca445113c142a542d54131c44553b2c445437543b 6 10
def qkp : Nat → Nat → Option Nat := hashLinksTagF (m 280) (s 280) 6 47 (unpackF 0x632f855144b4b9d02b30080f591f42efdc82d1cbd0ba15 4) (dagTraceF (m 280) (s 280) 6 qko)
def qkq (j : Nat) : Nat := unpackF 0x1010001000000010d308400008008720088080000200020000000000000800004100033f00000400000080000000000004000000040282c8024220a40000a03 11 j
def qkr (j : Nat) : Bool := dagCheckNodeF (m 280) (g 280) (hintBounds qkn (qkq j)) 47 (dagTraceF (m 280) (s 280) 6 qko) qkp j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qks : ∀ j, 0 ≤ j → j < 47 → qkr j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkt : cert 280 :=
  lowerFull (kc qdx (kc qdF (kc qdH (kc qdO (kc qd0 (kc qd1 (kc qkc (kc qkd (kc qkl (kc qkm (kc qeZ (kb0)))))))))))) (by decide +kernel) qks

theorem qku : cert 281 :=
  lowerAlias qaj (by decide +kernel) qkt
theorem qkv : cert 282 :=
  lowerAlias qbJ (by decide +kernel) qkt
theorem qkw : cert 283 :=
  lowerAlias qcK (by decide +kernel) qkt
theorem qkx : cert 284 :=
  lowerAlias qbQ (by decide +kernel) qkt
theorem qky : cert 285 :=
  lowerAlias qcQ (by decide +kernel) qkt
def qkz : List (Nat × List Nat × Nat × Nat) := []
def qkA : Nat → Nat × Nat := unpackForestF 0x70 1 3
def qkB : Nat → Nat → Option Nat := hashLinksTagF (m 286) (s 286) 2 2 (unpackF 0x90 4) (dagTraceF (m 286) (s 286) 2 qkA)
def qkC (j : Nat) : Nat := 0x0
def qkD (j : Nat) : Bool := dagCheckNodeF (m 286) (g 286) (hintBounds qkz (qkC j)) 2 (dagTraceF (m 286) (s 286) 2 qkA) qkB j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkE : ∀ j, 0 ≤ j → j < 2 → qkD j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkF : cert 286 :=
  lowerFull (kb0) (by decide +kernel) qkE

theorem qkG : cert 287 :=
  lowerAlias qcg (by decide +kernel) qkF
theorem qkH : cert 288 :=
  lowerAlias qby (by decide +kernel) qkF
def qkI : List (Nat × List Nat × Nat × Nat) := [e 288]
def qkJ : Nat → Nat × Nat := unpackForestF 0xf 1 4
def qkK : Nat → Nat → Option Nat := hashLinksTagF (m 289) (s 289) 4 2 (unpackF 0x2 4) (dagTraceF (m 289) (s 289) 4 qkJ)
def qkL (j : Nat) : Nat := unpackF 0x1 1 j
def qkM (j : Nat) : Bool := dagCheckNodeF (m 289) (g 289) (hintBounds qkI (qkL j)) 2 (dagTraceF (m 289) (s 289) 4 qkJ) qkK j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkN : ∀ j, 0 ≤ j → j < 2 → qkM j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkO : cert 289 :=
  lowerFull (kc qkH (kb0)) (by decide +kernel) qkN

theorem qkP : cert 290 :=
  lowerAlias qaj (by decide +kernel) qkO
def qkQ : List (Nat × List Nat × Nat × Nat) := [e 32, e 46, e 287, e 290]
def qkR : Nat → Nat × Nat := unpackForestF 0x5a05cb91793c098d12b1a46a188e5f49e0824d1a48e4c4d86890ad2399a6b8f0d38b5a35295e246aa00001541a00000702888ed716c909235d6a058e81583021d295a2625ab5175702f2d04610062624e2652a0624b1b8b4348d80000541442d8aa20914b52ca7943780a23493cec18060231a68e6e9720d2704b5c1a026b51540000299205b2831c0b295af0000048068b6524302597a500c09e0000000003a05a1b8a434d3da8ae12834a049d1e971702d0714c1a0765a0d06825ae4565a4b27c0a0812e3a0522426cf80d238225224e7d288344a4f12a0735c7b6ba4c065d129461442d03a9e51c000052b567b2920000000000000000000f6d143121cd04c5a4a2245118c2497934392809e52dedaa96835694885b174e09a1682e15048e85496da28d043a068a340c629aa00000a06ba6e4f068a1920191a296b6d35d02f000005c0ad1ed700000000005c0a4348dc000fd29522d4a23697a94ab16a39166b84cd7680a88db5e262885a11899a2a781b1a0722e9713ca7860470c05e94910f8125034d266aa4c514612a2a844 8 11
def qkS : Nat → Nat → Option Nat := hashLinksTagF (m 291) (s 291) 7 168 (unpackF 0xbc216f9d9fb542f27030f6a144ed60757ce45107269fc870f905740d2f505d3b500120809d597f94e8f989ada89e1fb15a08100005980dcafc366ffdb64448f0eab113007e00d9ee8f63318cc2205be8be0dceb4 4) (dagTraceF (m 291) (s 291) 7 qkR)
def qkT (j : Nat) : Nat := unpackF 0x2113f302f6300342100000040310141400003f0020021b02f07033000020000000007b0010003d711003400703001230120210000400001000210101030333004031710010009f3a16200335e541300120011200 4 j
def qkU (j : Nat) : Bool := dagCheckNodeF (m 291) (g 291) (hintBounds qkQ (qkT j)) 168 (dagTraceF (m 291) (s 291) 7 qkR) qkS j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkV : ∀ j, 0 ≤ j → j < 168 → qkU j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qkW : cert 291 :=
  lowerFull (kc qdR (kc qeb (kc qkG (kc qkP (kb0))))) (by decide +kernel) qkV

theorem qkX : cert 292 :=
  lowerAlias qaf (by decide +kernel) qkW
theorem qkY : cert 293 :=
  lowerAlias qac (by decide +kernel) qkW
theorem qkZ : cert 294 :=
  lowerAlias qaj (by decide +kernel) qkW
theorem qk0 : cert 295 :=
  lowerAlias qaQ (by decide +kernel) qkW
theorem qk1 : cert 296 :=
  lowerAlias qbK (by decide +kernel) qkW
theorem qk2 : cert 297 :=
  lowerAlias qcL (by decide +kernel) qkW
theorem qk3 : cert 298 :=
  lowerAlias qbj (by decide +kernel) qkW
theorem qk4 : cert 299 :=
  lowerAlias qcM (by decide +kernel) qkW
theorem qk5 : cert 300 :=
  lowerAlias qbL (by decide +kernel) qkW
theorem qk6 : cert 301 :=
  lowerAlias qbN (by decide +kernel) qkW
theorem qk7 : cert 302 :=
  lowerAlias qbQ (by decide +kernel) qkW
theorem qk8 : cert 303 :=
  lowerAlias qcl (by decide +kernel) qkW
theorem qk9 : cert 304 :=
  lowerAlias qcO (by decide +kernel) qkW
theorem qla : cert 305 :=
  lowerAlias qcQ (by decide +kernel) qkW
theorem qlb : cert 306 :=
  lowerAlias qbv (by decide +kernel) qhi
def qlc : List (Nat × List Nat × Nat × Nat) := [e 27, e 29, e 32, e 46, e 306]
def qld : Nat → Nat × Nat := unpackForestF 0xb95000001a94512a0992800004048c88ac00006025cc941a6ba6950000fb0d1cd0bb092e601bc04ba008f024b809105158000043560000049698076cc5528a81a548000103477c2e04959a68af850801bb011eb048445a65233e9420476a950 6 11
def qle : Nat → Nat → Option Nat := hashLinksTagF (m 307) (s 307) 7 46 (unpackF 0xe06eb08c04e320e807476180108127104334e534f85b1 4) (dagTraceF (m 307) (s 307) 7 qld)
def qlf (j : Nat) : Nat := unpackF 0x10242003f2010017f3a2033def704090048108c1f0013078a00001e1 5 j
def qlg (j : Nat) : Bool := dagCheckNodeF (m 307) (g 307) (hintBounds qlc (qlf j)) 46 (dagTraceF (m 307) (s 307) 7 qld) qle j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qlh : ∀ j, 0 ≤ j → j < 46 → qlg j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qli : cert 307 :=
  lowerFull (kc qdG (kc qdO (kc qdR (kc qeb (kc qlb (kb0)))))) (by decide +kernel) qlh

theorem qlj : cert 308 :=
  lowerAlias qac (by decide +kernel) qli
theorem qlk : cert 309 :=
  lowerAlias qae (by decide +kernel) qli
theorem qll : cert 310 :=
  lowerAlias qbD (by decide +kernel) qli
theorem qlm : cert 311 :=
  lowerAlias qaf (by decide +kernel) qli
theorem qln : cert 312 :=
  lowerAlias qai (by decide +kernel) qli
theorem qlo : cert 313 :=
  lowerAlias qaj (by decide +kernel) qli
theorem qlp : cert 314 :=
  lowerAlias qak (by decide +kernel) qli
theorem qlq : cert 315 :=
  lowerAlias qao (by decide +kernel) qli
theorem qlr : cert 316 :=
  lowerAlias qcz (by decide +kernel) qli
theorem qls : cert 317 :=
  lowerAlias qbj (by decide +kernel) qli
theorem qlt : cert 318 :=
  lowerAlias qbL (by decide +kernel) qli
theorem qlu : cert 319 :=
  lowerAlias qce (by decide +kernel) qli
theorem qlv : cert 320 :=
  lowerAlias qcE (by decide +kernel) qli
theorem qlw : cert 321 :=
  lowerAlias qbz (by decide +kernel) qli
theorem qlx : cert 322 :=
  lowerAlias qaQ (by decide +kernel) qli
theorem qly : cert 323 :=
  lowerAlias qaX (by decide +kernel) qli
theorem qlz : cert 324 :=
  lowerAlias qct (by decide +kernel) qli
theorem qlA : cert 325 :=
  lowerAlias qbN (by decide +kernel) qli
theorem qlB : cert 326 :=
  lowerAlias qcI (by decide +kernel) qli
theorem qlC : cert 327 :=
  lowerAlias qbf (by decide +kernel) qli
theorem qlD : cert 328 :=
  lowerAlias qcv (by decide +kernel) qli
theorem qlE : cert 329 :=
  lowerAlias qcJ (by decide +kernel) qli
theorem qlF : cert 330 :=
  lowerAlias qbA (by decide +kernel) qli
theorem qlG : cert 331 :=
  lowerAlias qbQ (by decide +kernel) qli
theorem qlH : cert 332 :=
  lowerAlias qbG (by decide +kernel) qli
theorem qlI : cert 333 :=
  lowerAlias qbU (by decide +kernel) qli
theorem qlJ : cert 334 :=
  lowerAlias qca (by decide +kernel) qli
theorem qlK : cert 335 :=
  lowerAlias qcB (by decide +kernel) qli
theorem qlL : cert 336 :=
  lowerAlias qcG (by decide +kernel) qli
theorem qlM : cert 337 :=
  lowerAlias qai (by decide +kernel) qhT
theorem qlN : cert 338 :=
  lowerAlias qak (by decide +kernel) qhT
def qlO : List (Nat × List Nat × Nat × Nat) := [e 32, e 46, e 337, e 338]
def qlP : Nat → Nat × Nat := unpackForestF 0x1b9a6b705d5c4bd9c53748ab000002368700d5171ab74b545b08d6cd6972290513cce28ba415b549ca7b5d9a68eda8d800004d047100b9c08d2680fdab44ba0367d1520ca70000056680f05097ca5800006d68a46d3d7a2edb25e034b97411de1a3cc83c0424a18131e01dbc037390b90612e689c9885cd24b4105426813d2235902991c9116e2ac683ca4688101726816c68444249cb8d7800001382ce2681a417889a7d32449a09f26d31722d679405f486dad36411c00000014996ad20000fdd04b0000196d1761a73b1497d2b806500c52e2b819ce24a000017d25dd043a06a8be48cc4a814354b66aca8d735c1e2f3460000134076689880000330bd6cd4a64ae41a4754298dcd14cc2b000009a03cbe4ae69a799c566727d0613d8422522458304f7413e6923af03400001c25008d271103f856b9068d5f0a633a4ec36b866169e025afa4fd12813409668a199c5e9a46f3452c8c998ba40036b8be4e5712b3735d8308eb6d1a0c15c1a4fd549b3493d722f6c1514f68a844c87891000005b8ba02971b9273ba486a482d4925e11b5d017cf098e091089a1bc34fb54b8464ef7d222fa474f6ab4895400002a25c85099344ef54a491347db6b8a6d70dda23c04f0000000001782300000a44ba9a0d32da685a49e84b9348da691a9134b0a49800003489a000000c2802054185a22f455000016c9593c22dea34d54ba16904881b800002368e46d2de92e6da5ce48a84493b2d1b000005c8ad84540789c6aa45d2490f011f482d6aa35 8 11
def qlQ : Nat → Nat → Option Nat := hashLinksTagF (m 339) (s 339) 7 234 (unpackF 0xe4fc1037777c137019780a601fe7905180bfbe5831b4c974a6fd2d609cee49f10610a0c8e3d03096ea0b24175870a3490d1e1b0f90310dc0b091c1dd8ef0690decda31009ddae35e69eedbddb67b14e8107cb6e91a42553045f5063074eb200040e6b21c8800107c340aac7e2021843aa00b77f022 4) (dagTraceF (m 339) (s 339) 7 qlP)
def qlR (j : Nat) : Nat := unpackF 0x132090321002300301300f00f020700b00001201300022047060700030603001000300703091000030003101020021010200000b307b03231071b12702163d0032030000820bf13f110320321007010100001100320030010021000b13000b00103000033300b00002021000203300030030017301 4 j
def qlS (j : Nat) : Bool := dagCheckNodeF (m 339) (g 339) (hintBounds qlO (qlR j)) 234 (dagTraceF (m 339) (s 339) 7 qlP) qlQ j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qlT : ∀ j, 0 ≤ j → j < 234 → qlS j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qlU : cert 339 :=
  lowerFull (kc qdR (kc qeb (kc qlM (kc qlN (kb0))))) (by decide +kernel) qlT

theorem qlV : cert 340 :=
  lowerAlias qbK (by decide +kernel) qlU
theorem qlW : cert 341 :=
  lowerAlias qac (by decide +kernel) qlU
theorem qlX : cert 342 :=
  lowerAlias qaf (by decide +kernel) qlU
theorem qlY : cert 343 :=
  lowerAlias qaj (by decide +kernel) qlU
theorem qlZ : cert 344 :=
  lowerAlias qaQ (by decide +kernel) qlU
theorem ql0 : cert 345 :=
  lowerAlias qcL (by decide +kernel) qlU
theorem ql1 : cert 346 :=
  lowerAlias qbj (by decide +kernel) qlU
theorem ql2 : cert 347 :=
  lowerAlias qcM (by decide +kernel) qlU
theorem ql3 : cert 348 :=
  lowerAlias qbL (by decide +kernel) qlU
theorem ql4 : cert 349 :=
  lowerAlias qcl (by decide +kernel) qlU
theorem ql5 : cert 350 :=
  lowerAlias qbN (by decide +kernel) qlU
theorem ql6 : cert 351 :=
  lowerAlias qcO (by decide +kernel) qlU
theorem ql7 : cert 352 :=
  lowerAlias qbQ (by decide +kernel) qlU
theorem ql8 : cert 353 :=
  lowerAlias qcQ (by decide +kernel) qlU
def ql9 : List (Nat × List Nat × Nat × Nat) := [e 27, e 29, e 32, e 46]
def qma : Nat → Nat × Nat := unpackForestF 0x3cd1cf12f311585c5a3c51cb93b40970c35680941e345428f0c45a78d7542506e941ca5046d74d81b2e52d215c100edb0153405e015d46d15215000000d8172ed1cf04700000f02f10d1c40470007d293c7c940f02e3c4b900503c4dcf02d1012c00003406c40378094800002e4dd485416d58b94740170f037000003a503c4b45c5680174395c32050d92d000007250 7 11
def qmb : Nat → Nat → Option Nat := hashLinksTagF (m 354) (s 354) 7 64 (unpackF 0xd5ac264ffef7b3f822fd0818c60c880ba58eeb0a9f10c9e0ecbf270f1ca43a01 4) (dagTraceF (m 354) (s 354) 7 qma)
def qmc (j : Nat) : Nat := unpackF 0xf0 4 (unpackF 0xede76b9de6eeb4e5 1 j)
def qmd (j : Nat) : Bool := dagCheckNodeF (m 354) (g 354) (hintBounds ql9 (qmc j)) 64 (dagTraceF (m 354) (s 354) 7 qma) qmb j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qme : ∀ j, 0 ≤ j → j < 64 → qmd j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qmf : cert 354 :=
  lowerFull (kc qdG (kc qdO (kc qdR (kc qeb (kb0))))) (by decide +kernel) qme

theorem qmg : cert 355 :=
  lowerAlias qaf (by decide +kernel) qmf
theorem qmh : cert 356 :=
  lowerAlias qbL (by decide +kernel) qmf
theorem qmi : cert 357 :=
  lowerAlias qb6 (by decide +kernel) qkk
def qmj : List (Nat × List Nat × Nat × Nat) := [e 31, e 32, e 37, e 279, e 357]
def qmk : Nat → Nat × Nat := unpackForestF 0x87466644000060448d2d5c503f45513a8d4a523a864a86469d37000030369e378f46323a502c53471c340000003f80549d27942c1f44524a302d8d46514a9d3f9e3f62373c368e4a444435386744334500007128 6 10
def qml : Nat → Nat → Option Nat := hashLinksTagF (m 358) (s 358) 7 42 (unpackF 0xe70194bcafa3503cc5a9e003986c2e9739258c7301 4) (dagTraceF (m 358) (s 358) 7 qmk)
def qmm (j : Nat) : Nat := unpackF 0xa0064402dc972020002020fb400f810003c40780080000000400 5 j
def qmn (j : Nat) : Bool := dagCheckNodeF (m 358) (g 358) (hintBounds qmj (qmm j)) 42 (dagTraceF (m 358) (s 358) 7 qmk) qml j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qmo : ∀ j, 0 ≤ j → j < 42 → qmn j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qmp : cert 358 :=
  lowerFull (kc qdQ (kc qdR (kc qd2 (kc qkm (kc qmi (kb0)))))) (by decide +kernel) qmo

theorem qmq : cert 359 :=
  lowerAlias qao (by decide +kernel) qmp
theorem qmr : cert 360 :=
  lowerAlias qaV (by decide +kernel) qmp
theorem qms : cert 361 :=
  lowerAlias qbC (by decide +kernel) qmp
theorem qmt : cert 362 :=
  lowerAlias qbe (by decide +kernel) qmp
theorem qmu : cert 363 :=
  lowerAlias qac (by decide +kernel) qmf
theorem qmv : cert 364 :=
  lowerAlias qaQ (by decide +kernel) qmf
theorem qmw : cert 365 :=
  lowerAlias qbj (by decide +kernel) qmf
theorem qmx : cert 366 :=
  lowerAlias qcE (by decide +kernel) qmf
theorem qmy : cert 367 :=
  lowerAlias qbN (by decide +kernel) qmf
theorem qmz : cert 368 :=
  lowerAlias qae (by decide +kernel) qmp
theorem qmA : cert 369 :=
  lowerAlias qce (by decide +kernel) qmf
theorem qmB : cert 370 :=
  lowerAlias qcI (by decide +kernel) qmf
theorem qmC : cert 371 :=
  lowerAlias qcJ (by decide +kernel) qmf
theorem qmD : cert 372 :=
  lowerAlias qaj (by decide +kernel) qmf
theorem qmE : cert 373 :=
  lowerAlias qct (by decide +kernel) qmf
theorem qmF : cert 374 :=
  lowerAlias qcv (by decide +kernel) qmf
theorem qmG : cert 375 :=
  lowerAlias qca (by decide +kernel) qmf
theorem qmH : cert 376 :=
  lowerAlias qcB (by decide +kernel) qmf
theorem qmI : cert 377 :=
  lowerAlias qbQ (by decide +kernel) qmf
theorem qmJ : cert 378 :=
  lowerAlias qbz (by decide +kernel) qmf
theorem qmK : cert 379 :=
  lowerAlias qak (by decide +kernel) qmf
theorem qmL : cert 380 :=
  lowerAlias qai (by decide +kernel) qmf
theorem qmM : cert 381 :=
  lowerAlias qaX (by decide +kernel) qmf
theorem qmN : cert 382 :=
  lowerAlias qbf (by decide +kernel) qmf
theorem qmO : cert 383 :=
  lowerAlias qbA (by decide +kernel) qmf
theorem qmP : cert 384 :=
  lowerAlias qbG (by decide +kernel) qmf
def qmQ : List (Nat × List Nat × Nat × Nat) := [e 42, e 43, e 44, e 45, e 46, e 47, e 48]
def qmR : Nat → Nat × Nat := unpackForestF 0x9e3f00 2 6
def qmS : Nat → Nat → Option Nat := hashLinksTagF (m 385) (s 385) 7 3 (unpackF 0x3a0 4) (dagTraceF (m 385) (s 385) 7 qmR)
def qmT (j : Nat) : Nat := unpackF 0x13ff80 7 j
def qmU (j : Nat) : Bool := dagCheckNodeF (m 385) (g 385) (hintBounds qmQ (qmT j)) 3 (dagTraceF (m 385) (s 385) 7 qmR) qmS j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qmV : ∀ j, 0 ≤ j → j < 3 → qmU j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qmW : cert 385 :=
  lowerFull (kc qd7 (kc qd8 (kc qd9 (kc qea (kc qeb (kc qec (kc qed (kb0)))))))) (by decide +kernel) qmV

theorem qmX : cert 386 :=
  lowerAlias qbM (by decide +kernel) qmW
theorem qmY : cert 387 :=
  lowerAlias qcN (by decide +kernel) qmW
theorem qmZ : cert 388 :=
  lowerAlias qcQ (by decide +kernel) qmW
theorem qm0 : cert 389 :=
  lowerAlias qcw (by decide +kernel) qmp
theorem qm1 : cert 390 :=
  lowerAlias qaj (by decide +kernel) qd0
theorem qm2 : cert 391 :=
  lowerAlias qbt (by decide +kernel) qkF
theorem qm3 : cert 392 :=
  lowerAlias qaM (by decide +kernel) qkO
def qm4 : List (Nat × List Nat × Nat × Nat) := [e 24, e 26, e 28, e 29, e 35, e 36, e 51, e 53, e 55, e 56, e 390, e 207, e 391, e 392, e 90, e 92]
def qm5 : Nat → Nat × Nat := unpackForestF 0xd13637281088ce101fcb92823252b250a58a4b72392e8b3084cd64272482d2e49d084ee3c1f2692100000b2134051a0c1400003ee68fdcd1dc58366828000002382026929774983a4e84026000001a09d2ed14000024b4e4d69508076101bc212b000008850211a5b9139490947a0f1c91c8d2329768c6e1323c2a2cc594909c1a06535a322a3f974ace40fa5c120000000000965021017c22374d08c34539c4a339a375529800001c4a5081301d07c9c096111dc202721272b491a3a2c4212362098420d535a74201e9646aee13004aa0e8267169cb314440a047836182980000139a727246012888a8dc00000d03e0000028551c525000000d47cb253a1125aca397249aa21125d1f0e92296472460f800000d0361a474b21324e2c4223f964929cd3508920d0545947c3492a100fa712959084b25063a280603c494852e93a4e282d24e4908c284d154262c9401a08cb49513498cb13923064d09325d2a0d1462524000001151dad04e 8 11
def qm6 : Nat → Nat → Option Nat := hashLinksTagF (m 393) (s 393) 7 153 (unpackF 0xdb23feeb87fb37b7801390bf850a286609b05adb50bc72f2c7256ef2955a00594009ea0aab64e7708bcd8768d076b302eaf0c0e6078540cf07402eeb88bf6fa1dbe56483aae7e66cf37a1c0e0 4) (dagTraceF (m 393) (s 393) 7 qm5)
def qm7 (j : Nat) : Nat := unpackF 0x10010000065b0e5b041000000001004000000001085b004040010000285b000000010000100100000000c20800000000000000000000000000010000100000000000004100000000000100003fc8ae6f687900000000424b0001000000000040104000000000090200430000000020030000000080410410000000000000027d424b8010100100011048000000002043000010000000807926e900000001000000790000000c0000323f004900000000100000010083000000400000000000000043000010030000004100000000401000000000000380cf00010040000000001000000000000000004101613000000048590040000000000104000110402a2c010100c010400000000000000000000000000043000000003000004100a41000100000000000008208070000000000000000 16 j
def qm8 (j : Nat) : Bool := dagCheckNodeF (m 393) (g 393) (hintBounds qm4 (qm7 j)) 153 (dagTraceF (m 393) (s 393) 7 qm5) qm6 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qm9 : ∀ j, 0 ≤ j → j < 153 → qm8 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qna : cert 393 :=
  lowerFull (kc qdx (kc qdF (kc qdH (kc qdO (kc qd0 (kc qd1 (kc qeg (kc qei (kc qek (kc qel (kc qm1 (kc qie (kc qm2 (kc qm3 (kc qeZ (kc qe1 (kb0))))))))))))))))) (by decide +kernel) qm9

theorem qnb : cert 394 :=
  lowerAlias qcN (by decide +kernel) qna
theorem qnc : cert 395 :=
  lowerAlias qbl (by decide +kernel) qmp
theorem qnd : cert 396 :=
  lowerAlias qcf (by decide +kernel) qmp
theorem qne : cert 397 :=
  lowerAlias qbM (by decide +kernel) qna
def qnf : List (Nat × List Nat × Nat × Nat) := [e 42, e 43, e 44, e 45, e 46, e 47, e 48]
def qng : Nat → Nat × Nat := unpackForestF 0x3f 1 6
def qnh : Nat → Nat → Option Nat := hashLinksTagF (m 398) (s 398) 7 2 (unpackF 0x3 4) (dagTraceF (m 398) (s 398) 7 qng)
def qni (j : Nat) : Nat := unpackF 0x7f 7 j
def qnj (j : Nat) : Bool := dagCheckNodeF (m 398) (g 398) (hintBounds qnf (qni j)) 2 (dagTraceF (m 398) (s 398) 7 qng) qnh j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qnk : ∀ j, 0 ≤ j → j < 2 → qnj j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qnl : cert 398 :=
  lowerFull (kc qd7 (kc qd8 (kc qd9 (kc qea (kc qeb (kc qec (kc qed (kb0)))))))) (by decide +kernel) qnk

theorem qnm : cert 399 :=
  lowerAlias qaO (by decide +kernel) qnl
theorem qnn : cert 400 :=
  lowerAlias qaj (by decide +kernel) qnl
theorem qno : cert 401 :=
  lowerAlias qaY (by decide +kernel) qnl
theorem qnp : cert 402 :=
  lowerAlias qbQ (by decide +kernel) qnl
theorem qnq : cert 403 :=
  lowerAlias qbt (by decide +kernel) qnl
theorem qnr : cert 404 :=
  lowerAlias qaK (by decide +kernel) qhM
theorem qns : cert 405 :=
  lowerAlias qac (by decide +kernel) qkk
theorem qnt : cert 406 :=
  lowerAlias qaN (by decide +kernel) qkk
def qnu : List (Nat × List Nat × Nat × Nat) := [e 22, e 50, e 57, e 60, e 61, e 191, e 404, e 405, e 406, e 89]
def qnv : Nat → Nat × Nat := unpackForestF 0x834a5056093683468b45504654570000003f6b568b5d6c561a4d6c5a000009460b47502c 5 11
def qnw : Nat → Nat → Option Nat := hashLinksTagF (m 407) (s 407) 7 18 (unpackF 0xf64bdcf06d92dd0d4f 4) (dagTraceF (m 407) (s 407) 7 qnv)
def qnx (j : Nat) : Nat := unpackF 0xe7da432000 10 (unpackF 0xb5bceeb2b 2 j)
def qny (j : Nat) : Bool := dagCheckNodeF (m 407) (g 407) (hintBounds qnu (qnx j)) 18 (dagTraceF (m 407) (s 407) 7 qnv) qnw j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qnz : ∀ j, 0 ≤ j → j < 18 → qny j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qnA : cert 407 :=
  lowerFull (kc qdp (kc qef (kc qem (kc qep (kc qeq (kc qhM (kc qnr (kc qns (kc qnt (kc qeY (kb0))))))))))) (by decide +kernel) qnz

theorem qnB : cert 408 :=
  lowerAlias qaj (by decide +kernel) qnA
theorem qnC : cert 409 :=
  lowerAlias qbq (by decide +kernel) qnA
theorem qnD : cert 410 :=
  lowerAlias qcp (by decide +kernel) qnA
theorem qnE : cert 411 :=
  lowerAlias qcm (by decide +kernel) qnA
theorem qnF : cert 412 :=
  lowerAlias qbk (by decide +kernel) qnA
theorem qnG : cert 413 :=
  lowerAlias qaj (by decide +kernel) qmW
theorem qnH : cert 414 :=
  lowerAlias qbQ (by decide +kernel) qmW
theorem qnI : cert 415 :=
  lowerAlias qcD (by decide +kernel) qd0
theorem qnJ : cert 416 :=
  lowerAlias qaw (by decide +kernel) qd0
theorem qnK : cert 417 :=
  lowerAlias qbI (by decide +kernel) qd0
def qnL : List (Nat × List Nat × Nat × Nat) := []
def qnM : Nat → Nat × Nat := unpackForestF 0x8329090826000083e204801fb0a081ed081c3c00008250077630 4 10
def qnN : Nat → Nat → Option Nat := hashLinksTagF (m 418) (s 418) 4 15 (unpackF 0x56a0a5f463207f8 4) (dagTraceF (m 418) (s 418) 4 qnM)
def qnO (j : Nat) : Nat := 0x0
def qnP (j : Nat) : Bool := dagCheckNodeF (m 418) (g 418) (hintBounds qnL (qnO j)) 15 (dagTraceF (m 418) (s 418) 4 qnM) qnN j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qnQ : ∀ j, 0 ≤ j → j < 15 → qnP j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qnR : cert 418 :=
  lowerFull (kb0) (by decide +kernel) qnQ

theorem qnS : cert 419 :=
  lowerAlias qbb (by decide +kernel) qnR
theorem qnT : cert 420 :=
  lowerAlias qa1 (by decide +kernel) qnR
def qnU : List (Nat × List Nat × Nat × Nat) := [e 26, e 34, e 40, e 41, e 415, e 416, e 166, e 417, e 404, e 419, e 420]
def qnV : Nat → Nat × Nat := unpackForestF 0x13134e2391309000000b110a243010d8a95f8791024242a0791a442a93400008c4f4000017111cc1c43911194c1f910fd3400000a84617910a94b1a0c0a81b388c4de441a0c59436131157c44000014b542a51d3254308c176442f0844e442a91800001c1123135520d04c2d465104c4a1391953608c5245c24280e8e12e284ed45342a49c26442a04c4c4636130124413111943d2a4fdd754380b8da4466110bc151309800005d091dc412a4acbd446ad42313a1a094e4401f090aa45650e8a1378c4d0a82a130963a4473d50000010910ab5338488a826770d44e454e8f93936000fca13f2a91148546a910000066910a03b549500000654f9a85000001393d139354538280d80000361104c2a8c4d800002a91ca812774d0e0222a128a2330b9111e5028d0d5030609104e4a43090ba404e4e90b542a92974445f9121244 8 10
def qnW : Nat → Nat → Option Nat := hashLinksTagF (m 421) (s 421) 7 142 (unpackF 0x9a09ab4020bb0c064fbae0e1c39c441dc03a3ba5160bba668e312d9aaee67c5cf66cc65c0e8612f02d42152a740d572446f10f7602050b0001e00f29071b573850a93e1eff269 4) (dagTraceF (m 421) (s 421) 7 qnV)
def qnX (j : Nat) : Nat := unpackF 0x802000000040010060080000600001800000000000000000000000000001c00001206000008212000040000000008402a010000000010104e0000000100000000000000000000002020000080001200001800000085010004020040000000000000000000000008210000000180000022c0000f00008c000000000001180400402c0000000000b2f921efe000028000000040480000000000000000000918000000000000014600c1180314608c00000042000000000000000000100600000001 11 j
def qnY (j : Nat) : Bool := dagCheckNodeF (m 421) (g 421) (hintBounds qnU (qnX j)) 142 (dagTraceF (m 421) (s 421) 7 qnV) qnW j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qnZ : ∀ j, 0 ≤ j → j < 142 → qnY j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qn0 : cert 421 :=
  lowerFull (kc qdF (kc qdT (kc qd5 (kc qd6 (kc qnI (kc qnJ (kc qgZ (kc qnK (kc qnr (kc qnS (kc qnT (kb0)))))))))))) (by decide +kernel) qnZ

theorem qn1 : cert 422 :=
  lowerAlias qaj (by decide +kernel) qn0
theorem qn2 : cert 423 :=
  lowerAlias qbQ (by decide +kernel) qn0
theorem qn3 : cert 424 :=
  lowerAlias qcP (by decide +kernel) qhM
def qn4 : List (Nat × List Nat × Nat × Nat) := [e 30, e 33, e 40, e 45, e 46, e 52, e 123, e 60, e 390, e 61, e 66, e 424, e 125, e 197, e 243]
def qn5 : Nat → Nat × Nat := unpackForestF 0x923d003f2c625b50905f9353925700002b66126d2c6a70241360925f923f0000935b9057923e 5 11
def qn6 : Nat → Nat → Option Nat := hashLinksTagF (m 425) (s 425) 8 19 (unpackF 0xd7210a20c69ad1f09e7 4) (dagTraceF (m 425) (s 425) 8 qn5)
def qn7 (j : Nat) : Nat := unpackF 0x761086fe9efc4cb8000 15 (unpackF 0x6125304929b091 3 j)
def qn8 (j : Nat) : Bool := dagCheckNodeF (m 425) (g 425) (hintBounds qn4 (qn7 j)) 19 (dagTraceF (m 425) (s 425) 8 qn5) qn6 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qn9 : ∀ j, 0 ≤ j → j < 19 → qn8 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qoa : cert 425 :=
  lowerFull (kc qdP (kc qdS (kc qd5 (kc qea (kc qeb (kc qeh (kc qfU (kc qep (kc qm1 (kc qeq (kc qev (kc qn3 (kc qf2 (kc qh4 (kc qjc (kb0)))))))))))))))) (by decide +kernel) qn9

theorem qob : cert 426 :=
  lowerAlias qcN (by decide +kernel) qoa
theorem qoc : cert 427 :=
  lowerAlias qbM (by decide +kernel) qoa
theorem qod : cert 428 :=
  lowerAlias qaj (by decide +kernel) qoa
theorem qoe : cert 429 :=
  lowerAlias qcQ (by decide +kernel) qoa
theorem qof : cert 430 :=
  lowerAlias qbQ (by decide +kernel) qoa
theorem qog : cert 431 :=
  lowerAlias qcO (by decide +kernel) qcX
theorem qoh : cert 432 :=
  lowerAlias qaL (by decide +kernel) qhT
theorem qoi : cert 433 :=
  lowerAlias qcs (by decide +kernel) qkk
theorem qoj : cert 434 :=
  lowerAlias qcy (by decide +kernel) qkk
def qok : List (Nat × List Nat × Nat × Nat) := [e 431, e 6, e 47, e 48, e 49, e 58, e 59, e 61, e 432, e 433, e 434]
def qol : Nat → Nat × Nat := unpackForestF 0x8ad5892466516a3b4522d74000024d28e82e984de985c20559034770520324652119bd6880974f05c3a0b193563ad5c0a4d20550e84786550e837028d4e92d9851c000098d1c000070170895d3b15eb156a08d6546d3a5598b4746d1c3c660c559b568988dce95a520da015d0cd683952ac8d43b6678db4e81d8b15ab45a645363b5d64958ea5a24d18502c3a0b400003a958003f00002b24d8b169834a609180000a0934000084d76125d400da62473a4b9b95c0e9494b476295000003a07983460f5a8eb479849c784400000385d0cd290046 7 11
def qom : Nat → Nat → Option Nat := hashLinksTagF (m 435) (s 435) 8 94 (unpackF 0x502a004bd3c045d1119e3c47d8a02080e67af94c53f729eda2520936c14ff2a02f0bf5c040f72a6cde40edcd510e3f 4) (dagTraceF (m 435) (s 435) 8 qol)
def qon (j : Nat) : Nat := unpackF 0x952bfcb4000 11 (unpackF 0xa2028aaa2a8aaa8889ca6aa82a280aa8a00c00a8b8aa822 2 j)
def qoo (j : Nat) : Bool := dagCheckNodeF (m 435) (g 435) (hintBounds qok (qon j)) 94 (dagTraceF (m 435) (s 435) 8 qol) qom j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qop : ∀ j, 0 ≤ j → j < 94 → qoo j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qoq : cert 435 :=
  lowerFull (kc qog (kc qc3 (kc qec (kc qed (kc qee (kc qen (kc qeo (kc qeq (kc qoh (kc qoi (kc qoj (kb0)))))))))))) (by decide +kernel) qop

theorem qor : cert 436 :=
  lowerAlias qaO (by decide +kernel) qoq
theorem qos : cert 437 :=
  lowerAlias qbb (by decide +kernel) qoq
theorem qot : cert 438 :=
  lowerAlias qbE (by decide +kernel) qoq
def qou : List (Nat × List Nat × Nat × Nat) := []
def qov : Nat → Nat × Nat := unpackForestF 0x1f 1 5
def qow : Nat → Nat → Option Nat := hashLinksTagF (m 439) (s 439) 4 2 (unpackF 0x8 4) (dagTraceF (m 439) (s 439) 4 qov)
def qox (j : Nat) : Nat := 0x0
def qoy (j : Nat) : Bool := dagCheckNodeF (m 439) (g 439) (hintBounds qou (qox j)) 2 (dagTraceF (m 439) (s 439) 4 qov) qow j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qoz : ∀ j, 0 ≤ j → j < 2 → qoy j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qoA : cert 439 :=
  lowerFull (kb0) (by decide +kernel) qoz

theorem qoB : cert 440 :=
  lowerAlias qaU (by decide +kernel) qhM
theorem qoC : cert 441 :=
  lowerAlias qcN (by decide +kernel) qhM
def qoD : List (Nat × List Nat × Nat × Nat) := [e 439, e 22, e 43, e 44, e 48, e 51, e 54, e 56, e 60, e 207, e 191, e 404, e 440, e 441, e 89, e 92, e 208]
def qoE : Nat → Nat × Nat := unpackForestF 0x1e92d02e0b4bc4a8211840f0a5a147c256c0000000f8b7e5684998a3d14ade55b012003f 4 11
def qoF : Nat → Nat → Option Nat := hashLinksTagF (m 442) (s 442) 8 19 (unpackF 0x2e2bc7c2a0071ca62c5 4) (dagTraceF (m 442) (s 442) 8 qoE)
def qoG (j : Nat) : Nat := unpackF 0x1c8da43779c5fc8ffc0000 17 (unpackF 0xca70b6806d425c 3 j)
def qoH (j : Nat) : Bool := dagCheckNodeF (m 442) (g 442) (hintBounds qoD (qoG j)) 19 (dagTraceF (m 442) (s 442) 8 qoE) qoF j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qoI : ∀ j, 0 ≤ j → j < 19 → qoH j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qoJ : cert 442 :=
  lowerFull (kc qoA (kc qdp (kc qd8 (kc qd9 (kc qed (kc qeg (kc qej (kc qel (kc qep (kc qie (kc qhM (kc qnr (kc qoB (kc qoC (kc qeY (kc qe1 (kc qil (kb0)))))))))))))))))) (by decide +kernel) qoI

theorem qoK : cert 443 :=
  lowerAlias qaj (by decide +kernel) qoJ
theorem qoL : cert 444 :=
  lowerAlias qbQ (by decide +kernel) qkF
theorem qoM : cert 445 :=
  lowerAlias qcm (by decide +kernel) qhM
theorem qoN : cert 446 :=
  lowerAlias qaY (by decide +kernel) qhT
theorem qoO : cert 447 :=
  lowerAlias qaP (by decide +kernel) qnR
theorem qoP : cert 448 :=
  lowerAlias qaL (by decide +kernel) qnR
theorem qoQ : cert 449 :=
  lowerAlias qaZ (by decide +kernel) qnR
theorem qoR : cert 450 :=
  lowerAlias qaV (by decide +kernel) qnR
theorem qoS : cert 451 :=
  lowerAlias qcx (by decide +kernel) qnR
theorem qoT : cert 452 :=
  lowerAlias qaQ (by decide +kernel) qkO
def qoU : List (Nat × List Nat × Nat × Nat) := [e 35, e 390]
def qoV : Nat → Nat × Nat := unpackForestF 0x87800000fc8d9a61235 3 10
def qoW : Nat → Nat → Option Nat := hashLinksTagF (m 453) (s 453) 5 6 (unpackF 0xd0e52c 4) (dagTraceF (m 453) (s 453) 5 qoV)
def qoX (j : Nat) : Nat := unpackF 0xc0 2 j
def qoY (j : Nat) : Bool := dagCheckNodeF (m 453) (g 453) (hintBounds qoU (qoX j)) 6 (dagTraceF (m 453) (s 453) 5 qoV) qoW j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qoZ : ∀ j, 0 ≤ j → j < 6 → qoY j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qo0 : cert 453 :=
  lowerFull (kc qd0 (kc qm1 (kb0))) (by decide +kernel) qoZ

def qo1 : List (Nat × List Nat × Nat × Nat) := [e 447, e 448]
def qo2 : Nat → Nat × Nat := unpackForestF 0x14305d0194e000194264d60206044c4c649bc38007d93689018196494000 4 10
def qo3 : Nat → Nat → Option Nat := hashLinksTagF (m 454) (s 454) 5 17 (unpackF 0x4dc09a7daaa1b1680 4) (dagTraceF (m 454) (s 454) 5 qo2)
def qo4 (j : Nat) : Nat := unpackF 0x11459d14 2 j
def qo5 (j : Nat) : Bool := dagCheckNodeF (m 454) (g 454) (hintBounds qo1 (qo4 j)) 17 (dagTraceF (m 454) (s 454) 5 qo2) qo3 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qo6 : ∀ j, 0 ≤ j → j < 17 → qo5 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qo7 : cert 454 :=
  lowerFull (kc qoO (kc qoP (kb0))) (by decide +kernel) qo6

theorem qo8 : cert 455 :=
  lowerAlias qaj (by decide +kernel) qo7
def qo9 : List (Nat × List Nat × Nat × Nat) := [e 35, e 45, e 46, e 49, e 390, e 444, e 275, e 445, e 446, e 447, e 448, e 449, e 450, e 451, e 452, e 453, e 455]
def qpa : Nat → Nat × Nat := unpackForestF 0x284d4b75a2891bc2c5a38096b4d054ca300000094a8f68f8e0a32e813694b8260e8e1ab80000534b4f695a88ab11854024a94491cf09a3b9461a29c00001e13003930b94a902d695da59f9545748e411b0e0108a9567b4a8161504d22ae9453828e28919e2360c8541126a7e951b9b6288261947a784d4e0aba704600000ce8d0b12a033565d02e00000e097bf146ae05780952e825aba370000050559823530154a26af18551452a04854bc08c7006ca11909235380ae045504daea714e136a2845111c204c92db248a6c511e1a494166bf46a00000000059239a46ba28d04652a86c5825288700a4b032000003826e584b000001c12eba09f7411ce0969406a0000070511b4901c3497a4a8500c1451e9c05b3848aae8fe892329b411708ca0d008caa2e944518b270918b4900d046ae04f14550a228d1349204c0ba07c000014146386829a4d1ee28969220007f2a550e023d12575a28c00001341a339345768e7a481f823141545d036ae0ec362d000003802ea61197ca204866a46a2500c851229f964786ab011b2d93000000ae05e5a568652a1c0230000144916e42a1c14528460f051289a0d10464f6ac00002da362b837706b8b408ce9221c03b83240504f95c1f8000012068b2550e017a8a55 8 11
def qpb : Nat → Nat → Option Nat := hashLinksTagF (m 456) (s 456) 8 196 (unpackF 0xf3297ca055f2ced0c0713b4650eb687c2e74e0215bd2939800c206d49098231406c82a0c7ec11caca33b6527000d3948f0801808ecb80ec2ffc141675b2ea178b437b9036f22d34b800896732310bc02ff54573043450b165ff03099291f07404351 4) (dagTraceF (m 456) (s 456) 8 qpa)
def qpc (j : Nat) : Nat := unpackF 0xfe6ff737f503faddf7817990fc683e320f10bf828b801ca0000 17 (unpackF 0x50952096910050043049910014008282339042b244470445890010007409450905308516005900152049832002204004105a0799b4091525456592420646988455470552407444702085591800a210044140300094092a53440059240527904444 4 j)
def qpd (j : Nat) : Bool := dagCheckNodeF (m 456) (g 456) (hintBounds qo9 (qpc j)) 196 (dagTraceF (m 456) (s 456) 8 qpa) qpb j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qpe : ∀ j, 0 ≤ j → j < 196 → qpd j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qpf : cert 456 :=
  lowerFull (kc qd0 (kc qea (kc qeb (kc qee (kc qm1 (kc qoL (kc qkc (kc qoM (kc qoN (kc qoO (kc qoP (kc qoQ (kc qoR (kc qoS (kc qoT (kc qo0 (kc qo8 (kb0)))))))))))))))))) (by decide +kernel) qpe

theorem qpg : cert 457 :=
  lowerAlias qbM (by decide +kernel) qpf
theorem qph : cert 458 :=
  lowerAlias qcN (by decide +kernel) qpf
theorem qpi : cert 459 :=
  lowerAlias qaY (by decide +kernel) qoq
theorem qpj : cert 460 :=
  lowerAlias qbt (by decide +kernel) qoq
theorem qpk : cert 461 :=
  lowerAlias qcH (by decide +kernel) qoq
theorem qpl : cert 462 :=
  lowerAlias qaj (by decide +kernel) qoq
theorem qpm : cert 463 :=
  lowerAlias qbQ (by decide +kernel) qoq
theorem qpn : cert 464 :=
  lowerAlias qcb (by decide +kernel) qoq
theorem qpo : cert 465 :=
  lowerAlias qch (by decide +kernel) qoq
theorem qpp : cert 466 :=
  lowerAlias qcC (by decide +kernel) qoq
theorem qpq : cert 467 :=
  lowerAlias qaQ (by decide +kernel) qhT
theorem qpr : cert 468 :=
  lowerAlias qca (by decide +kernel) qhT
def qps : List (Nat × List Nat × Nat × Nat) := [e 10, e 16, e 42, e 44, e 46, e 47, e 48, e 49, e 62, e 64, e 66, e 467, e 468, e 115]
def qpt : Nat → Nat × Nat := unpackForestF 0x1e14dc964461b4000000000205920d500000581a948535217c6c58511a94857480dc785b0000161665919143663cdb023554c0ed616a0654933554c0dda458000fd81522a51133575216d64665ed6054651e15c000002511446657191a24c84591406a500e5312e5a181203b480fd786058199335646184e03700000195e4c16ce03f380ed815e1a93140664c15c54641e17d312d 7 11
def qpu : Nat → Nat → Option Nat := hashLinksTagF (m 469) (s 469) 8 66 (unpackF 0xfe700040a4f4be1a097eaa6dc109edc9b701109674854911e4a6c001eef6ee204f 4) (dagTraceF (m 469) (s 469) 8 qpt)
def qpv (j : Nat) : Nat := unpackF 0x26d854909b4186451d11f021503f40fb017c000 14 (unpackF 0x6040040004700790043404349230a091040460860004459990016900149004111a 4 j)
def qpw (j : Nat) : Bool := dagCheckNodeF (m 469) (g 469) (hintBounds qps (qpv j)) 66 (dagTraceF (m 469) (s 469) 8 qpt) qpu j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qpx : ∀ j, 0 ≤ j → j < 66 → qpw j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qpy : cert 469 :=
  lowerFull (kc qc7 (kc qdd (kc qd7 (kc qd9 (kc qeb (kc qec (kc qed (kc qee (kc qer (kc qet (kc qev (kc qpq (kc qpr (kc qfM (kb0))))))))))))))) (by decide +kernel) qpx

theorem qpz : cert 470 :=
  lowerAlias qaj (by decide +kernel) qpy
theorem qpA : cert 471 :=
  lowerAlias qbQ (by decide +kernel) qoJ
theorem qpB : cert 472 :=
  lowerAlias qcQ (by decide +kernel) qoJ
theorem qpC : cert 473 :=
  lowerAlias qbM (by decide +kernel) qoJ
theorem qpD : cert 474 :=
  lowerAlias qbQ (by decide +kernel) qpy
theorem qpE : cert 475 :=
  lowerAlias qcN (by decide +kernel) qoJ
theorem qpF : cert 476 :=
  lowerAlias qbM (by decide +kernel) qpy
theorem qpG : cert 477 :=
  lowerAlias qcN (by decide +kernel) qpy
theorem qpH : cert 478 :=
  lowerAlias qcQ (by decide +kernel) qpy
def qpI : List (Nat × List Nat × Nat × Nat) := [e 45, e 46, e 49, e 207, e 67, e 68, e 417, e 449, e 455, e 168, e 200, e 204]
def qpJ : Nat → Nat × Nat := unpackForestF 0xb02e0000a954b0460950b357003fb02fe0442460b86db022b045ba60b14499444834000022600b51c9400000b146b12e83578944085d7247 5 11
def qpK : Nat → Nat → Option Nat := hashLinksTagF (m 479) (s 479) 8 28 (unpackF 0xb0db52663d76053a9051c027ab35 4) (dagTraceF (m 479) (s 479) 8 qpJ)
def qpL (j : Nat) : Nat := unpackF 0xe26db70ff000 12 (unpackF 0x455d45584d4551 2 j)
def qpM (j : Nat) : Bool := dagCheckNodeF (m 479) (g 479) (hintBounds qpI (qpL j)) 28 (dagTraceF (m 479) (s 479) 8 qpJ) qpK j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qpN : ∀ j, 0 ≤ j → j < 28 → qpM j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qpO : cert 479 :=
  lowerFull (kc qea (kc qeb (kc qee (kc qie (kc qew (kc qex (kc qnK (kc qoQ (kc qo8 (kc qg7 (kc qh7 (kc qib (kb0))))))))))))) (by decide +kernel) qpN

theorem qpP : cert 480 :=
  lowerAlias qaj (by decide +kernel) qpO
theorem qpQ : cert 481 :=
  lowerAlias qap (by decide +kernel) qpO
theorem qpR : cert 482 :=
  lowerAlias qbQ (by decide +kernel) qpO
theorem qpS : cert 483 :=
  lowerAlias qaB (by decide +kernel) qpO
theorem qpT : cert 484 :=
  lowerAlias qcK (by decide +kernel) qd0
theorem qpU : cert 485 :=
  lowerAlias qbA (by decide +kernel) qhT
def qpV : List (Nat × List Nat × Nat × Nat) := [e 24, e 29, e 38, e 286, e 191, e 192, e 485]
def qpW : Nat → Nat × Nat := unpackForestF 0x2827007e81ba8d6e54000282b9151454a916927 4 10
def qpX : Nat → Nat → Option Nat := hashLinksTagF (m 486) (s 486) 6 11 (unpackF 0x51b370c9c43 4) (dagTraceF (m 486) (s 486) 6 qpW)
def qpY (j : Nat) : Nat := unpackF 0x17fb801f000000206384 7 j
def qpZ (j : Nat) : Bool := dagCheckNodeF (m 486) (g 486) (hintBounds qpV (qpY j)) 11 (dagTraceF (m 486) (s 486) 6 qpW) qpX j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qp0 : ∀ j, 0 ≤ j → j < 11 → qpZ j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qp1 : cert 486 :=
  lowerFull (kc qdx (kc qdO (kc qd3 (kc qkF (kc qhM (kc qhT (kc qpU (kb0)))))))) (by decide +kernel) qp0

theorem qp2 : cert 487 :=
  lowerAlias qcN (by decide +kernel) qp1
theorem qp3 : cert 488 :=
  lowerAlias qcm (by decide +kernel) qgm
theorem qp4 : cert 489 :=
  lowerAlias qaj (by decide +kernel) qp1
def qp5 : List (Nat × List Nat × Nat × Nat) := [e 439, e 43, e 44, e 48, e 50, e 51, e 55, e 56, e 57, e 484, e 61, e 404, e 445, e 91, e 92, e 134, e 487, e 488, e 489, e 208]
def qp6 : Nat → Nat × Nat := unpackForestF 0x1944655003fc92c0000002c57b4bb24fb512e45b559d44 4 10
def qp7 : Nat → Nat → Option Nat := hashLinksTagF (m 490) (s 490) 8 13 (unpackF 0xc42d00fa17f82 4) (dagTraceF (m 490) (s 490) 8 qp6)
def qp8 (j : Nat) : Nat := unpackF 0xfe48c1371600cff00000 20 (unpackF 0x1b816d9 2 j)
def qp9 (j : Nat) : Bool := dagCheckNodeF (m 490) (g 490) (hintBounds qp5 (qp8 j)) 13 (dagTraceF (m 490) (s 490) 8 qp6) qp7 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qqa : ∀ j, 0 ≤ j → j < 13 → qp9 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qqb : cert 490 :=
  lowerFull (kc qoA (kc qd8 (kc qd9 (kc qed (kc qef (kc qeg (kc qek (kc qel (kc qem (kc qpT (kc qeq (kc qnr (kc qoM (kc qe0 (kc qe1 (kc qgn (kc qp2 (kc qp3 (kc qp4 (kc qil (kb0))))))))))))))))))))) (by decide +kernel) qqa

theorem qqc : cert 491 :=
  lowerAlias qaj (by decide +kernel) qqb
theorem qqd : cert 492 :=
  lowerAlias qbZ (by decide +kernel) qpO
theorem qqe : cert 493 :=
  lowerAlias qbq (by decide +kernel) qhM
def qqf : List (Nat × List Nat × Nat × Nat) := [e 25, e 52, e 70, e 73, e 74, e 76, e 80, e 82, e 83, e 84, e 235, e 493, e 93, e 121, e 205, e 241]
def qqg : Nat → Nat × Nat := unpackForestF 0x3315cf0910000052912c45d7ad5249277d178a824640924a4734917cb5a404e6c25f00002f93db04dd60244c1139d6c7a1523134381124a5f0c4ce345e000034b4e00002494792079184652492d35e7651b1934b051ac24792098313bcc052f244eb5bac24b000010135ea9bb2a449a9136c5eb04ea4a3776528003f0c4fc5244b052851444691c0000a75b1014da8110000058911656e6b1b2c45e341186934be4d7da463a111626ecc4d0a0249294fc04400001482452d5369459292d7a448c914c24300002c136cf1b4d0440c4de4c5d00001e04430119013d3092fac6e3093c00009317c000093178f02458dba4a3b924bdda4a20110595c4693fd946481310131f8910c247b117ec15fd24d5293d30112d139be537cd6db08edda46 7 11
def qqh : Nat → Nat → Option Nat := hashLinksTagF (m 494) (s 494) 8 127 (unpackF 0x630b31e6a94414e04571e17a7ec0b0b8f9f049806ba2d0da03203c7a29aa09a40ead9c8cfb04ad50064c88f0f11250f37bc507085897ae23b819b8f28785def 4) (dagTraceF (m 494) (s 494) 8 qqg)
def qqi (j : Nat) : Nat := unpackF 0xa1304bf411380f310b75093903bf005f0000 16 (unpackF 0x402012220660013006162660002240100215000120010061208062640060016031066000520060120160212670060652020601120001006063600600416 4 j)
def qqj (j : Nat) : Bool := dagCheckNodeF (m 494) (g 494) (hintBounds qqf (qqi j)) 127 (dagTraceF (m 494) (s 494) 8 qqg) qqh j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qqk : ∀ j, 0 ≤ j → j < 127 → qqj j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qql : cert 494 :=
  lowerFull (kc qdy (kc qeh (kc qez (kc qeC (kc qeD (kc qeF (kc qeJ (kc qeL (kc qeM (kc qeN (kc qiS (kc qqe (kc qe2 (kc qfS (kc qic (kc qi4 (kb0))))))))))))))))) (by decide +kernel) qqk

theorem qqm : cert 495 :=
  lowerAlias qbQ (by decide +kernel) qql
theorem qqn : cert 496 :=
  lowerAlias qaj (by decide +kernel) qql
theorem qqo : cert 497 :=
  lowerAlias qcQ (by decide +kernel) qqb
theorem qqp : cert 498 :=
  lowerAlias qbM (by decide +kernel) qql
theorem qqq : cert 499 :=
  lowerAlias qbQ (by decide +kernel) qqb
theorem qqr : cert 500 :=
  lowerAlias qcN (by decide +kernel) qql
theorem qqs : cert 501 :=
  lowerAlias qcQ (by decide +kernel) qql
theorem qqt : cert 502 :=
  lowerAlias qcN (by decide +kernel) qqb
theorem qqu : cert 503 :=
  lowerAlias qbM (by decide +kernel) qqb
def qqv : List (Nat × List Nat × Nat × Nat) := [e 22, e 26, e 30, e 31, e 34, e 37, e 38, e 39, e 46, e 123, e 275, e 194, e 89, e 124, e 138, e 195, e 243]
def qqw : Nat → Nat × Nat := unpackForestF 0x5a9509a2403a83400000849343785475a514923205955000002624b2635f828542634d3b9602c05b00000062486185f8784d7ba528a95a7b85695a43802508a856212585601e711208084426347000005615729b5a5602c8083e0c8150d94091824169345ba3062a582c04b64154030245635384060320545612d000000000021a494b83c0000095a4b843602c01532468659546123075950a08542612261a5b13b5b0c86a8f3400000065b582c45769120071502c05303b5813a324b05a959433ea66261416785a4b8447f844212602601d00000618575f121000003b3406414e34c562fa54000003eb6239a505f35a000006c46895b475f1205995c7fa5a3c23905854000004b25a5935953834441344d2602a03c7585d860149594b8f8142c05f8a8525f15b4b0567a0345625b901346c844390443204c66347959232a3403a0545f1302c45f6b9408a85a56253000004d25013857000005604e750475303413a52051295603634b56261490000096a5900000509502a1540000061b561da486604713a5a1c01e3eb6a6d1549581f5f4570003f571562e16d00000752309b9404a35b000009c93c000005725a263450000003a5800000900347b85a31a6c2601f2013446134660435f1316604f5612e7504f1395a3c034600444603429a5a2615b2e3613236800000680502c3520000077129000008a84a0cb6a6003e67a5a6604b261532601e5612f188548785d0b2305f3405635b263577504b05b595615f0c8662a0440000096a61828240b044000008185a2184582964619226446996a517503b753475f1532c0579f02434a52000000cb625506487855564576c36856b6087b4556232000009584f00000750435f01e869388a85e0000062a506603b19944560560000000000000006785649a303c036569604b82495b4f261236035931b50212500000086a38000007534f8b134000002e260261510000039230650344b25281856828348416c260477e14a8284c02044000002625b2b1499902c5602e9796000000000008b929779448ab523203c958474912d2e06c371204d154000005623308950340442a02400000878454d25804a3061c561f94487b4d210545e2526634f5645f5f25a9c9443e9665f45f61a53000006ac6932a50808167ba5a 9 11
def qqx : Nat → Nat → Option Nat := hashLinksTagF (m 504) (s 504) 8 333 (unpackF 0x5a00e00e104c1f8d08800b6ba5cc83800846159b4e1dc397400e607704663f138260b551418caa68f85d0010e89c057d0b4dbb570950aeaa9906c461b7b8ff7135d730070095a1ac8a0e011032ab5c9713390b2a020c2080bb8432ce98ac9f902ab06a0f039a7ec00654e4ae44f206a40a0aac83f4bc80b1ca91790706b8f0d6eb000f48e951c7f0b0e008f06b03b480c70da82b00d980d954902d370fcc7c064f87622e06ba3 4) (dagTraceF (m 504) (s 504) 8 qqw)
def qqy (j : Nat) : Nat := unpackF 0x694aa0616412a0895028a80a0203c001dd80dbc067e0000 17 (unpackF 0x6550500560710166006616536768016010a010650511034010000020705010a65500070075201910065109200570015100170559005016500301757513005715177601099090010a71090100957166521a09050505061000100754710201115092000305006060912050521459500660050075957176601671097709072560000a000005601a05500075061005150770000507260090601510502600066010550514097905505 4 j)
def qqz (j : Nat) : Bool := dagCheckNodeF (m 504) (g 504) (hintBounds qqv (qqy j)) 333 (dagTraceF (m 504) (s 504) 8 qqw) qqx j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qqA : ∀ j, 0 ≤ j → j < 333 → qqz j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qqB : cert 504 :=
  lowerFull (kc qdp (kc qdF (kc qdP (kc qdQ (kc qdT (kc qd2 (kc qd3 (kc qd4 (kc qeb (kc qfU (kc qkc (kc qhV (kc qeY (kc qf1 (kc qgx (kc qh2 (kc qjc (kb0)))))))))))))))))) (by decide +kernel) qqA

theorem qqC : cert 505 :=
  lowerAlias qcN (by decide +kernel) qqB
theorem qqD : cert 506 :=
  lowerAlias qcQ (by decide +kernel) qqB
theorem qqE : cert 507 :=
  lowerAlias qbM (by decide +kernel) qqB
theorem qqF : cert 508 :=
  lowerAlias qbQ (by decide +kernel) qqB
theorem qqG : cert 509 :=
  lowerAlias qaj (by decide +kernel) qqB
theorem qqH : cert 510 :=
  lowerAlias qaF (by decide +kernel) qd0
theorem qqI : cert 511 :=
  lowerAlias qbO (by decide +kernel) qhM
theorem qqJ : cert 512 :=
  lowerAlias qaO (by decide +kernel) qhT
def qqK : List (Nat × List Nat × Nat × Nat) := [e 22, e 23, e 25, e 30, e 33, e 34, e 35, e 37, e 38, e 39, e 255, e 510, e 60, e 390, e 444, e 404, e 275, e 511, e 512, e 440, e 445, e 446, e 448, e 449, e 450, e 452, e 89, e 453]
def qqL : Nat → Nat × Nat := unpackForestF 0x4a4da00000301ad425e1f0a920501492b00000b22434e5613a2e832360c48b5097c00004e2429e2b48f5a8adb686057808b400000312fb535c2908a8c9a9c5371c8240000094565842cb13622c2b01915c0000000000c48c8c1bac4a51a4540c03a00002ca2fcf4654b6dd38968ee2f4f1589b6d894484e5374f46db26820000188223095d2902e72950301ea795a00000c44c431ab800002c6d88f1b8e5220602f51adc9a0900000000003a2901807ced2f07158466dd6497c00001485f294b4000003013d905e140dc72094e5b30623bac4b4ca9a0000041a687e4a4c2d74adaaaf26c0000000000312d86047000008c150312bd4252238a4184ac302fa546d000001891c3091d784f626dc3a4d80daa4ca56b128c38d09012035a6a5d4dc8e540712f062535d4a8291aa862ecf1560c6bf3817a322fa2b5cb2266f81518518cf455474dc1854d882b06121036ad431b40c2aa8d626b0dd6411800002746db22b6c448400000615b524a8ba9988e2f279427e4bcacdb18408bb1600c06e945a5e92f8eb6d00000c296549b71f8340007e00000300f00000b26b720d7abda727a5e9e2b21917c309483a46 8 11
def qqM : Nat → Nat → Option Nat := hashLinksTagF (m 513) (s 513) 8 180 (unpackF 0x502bd710bae2bc0272bd30be2f440d7af600ef9fb062232adee9406c12a90170ed85ab00634ba401607ea512ec09122a00550734149901c7942611084d8e11aa8c8a90ef93e548e67b0f0f0cd5e4dd37ed170e81e0f0edb3371b 4) (dagTraceF (m 513) (s 513) 8 qqL)
def qqN (j : Nat) : Nat := unpackF 0xc000080b751060b1110e7a030860a0118c393150ef81250c780019c360153e33091060250806022110d721000eb200549620043a9175506008053a308043a904430ef01158c300150df0005820000519700041ab00030db000180a0000000 28 (unpackF 0xa83240a460880206840338c74081e052eb3004061d40063c02c0163c447500aa3402258cef10610018c3619c0005460c2c18a830b414020800039400000f8028c73d6a304b0022c400001102813120ab144c0284251d59508cd5140058881538063280264016300000d010080c71c3aa0 5 j)
def qqO (j : Nat) : Bool := dagCheckNodeF (m 513) (g 513) (hintBounds qqK (qqN j)) 180 (dagTraceF (m 513) (s 513) 8 qqL) qqM j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qqP : ∀ j, 0 ≤ j → j < 180 → qqO j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qqQ : cert 513 :=
  lowerFull (kc qdp (kc qdw (kc qdy (kc qdP (kc qdS (kc qdT (kc qd0 (kc qd2 (kc qd3 (kc qd4 (kc qju (kc qqH (kc qep (kc qm1 (kc qoL (kc qnr (kc qkc (kc qqI (kc qqJ (kc qoB (kc qoM (kc qoN (kc qoP (kc qoQ (kc qoR (kc qoT (kc qeY (kc qo0 (kb0))))))))))))))))))))))))))))) (by decide +kernel) qqP

theorem qqR : cert 514 :=
  lowerAlias qbM (by decide +kernel) qqQ
theorem qqS : cert 515 :=
  lowerAlias qcN (by decide +kernel) qqQ
theorem qqT : cert 516 :=
  lowerAlias qaj (by decide +kernel) qqQ
theorem qqU : cert 517 :=
  lowerAlias qbQ (by decide +kernel) qqQ
theorem qqV : cert 518 :=
  lowerAlias qcQ (by decide +kernel) qqQ
def qqW : List (Nat × List Nat × Nat × Nat) := [e 5, e 22, e 23, e 24, e 25, e 26, e 27, e 28, e 29, e 30, e 31, e 32, e 34, e 35, e 36, e 37, e 38, e 50, e 57, e 60, e 61, e 275, e 90, e 104, e 130, e 486]
def qqX : Nat → Nat × Nat := unpackForestF 0x5347003f00002c5a0b57534f81568146d14a49462856d2320000d357d3472b66235d8154d12dd24a7262d25ad037d04700000a46d02d 5 11
def qqY : Nat → Nat → Option Nat := hashLinksTagF (m 519) (s 519) 8 27 (unpackF 0xfe0451af1f9d08dc4899be6308c 4) (dagTraceF (m 519) (s 519) 8 qqX)
def qqZ (j : Nat) : Nat := unpackF 0xc7a2455d8a9a81fa7fbc1a8d5b06b67e8079f6200a7fe8000000 26 (unpackF 0xb05c12dc42db14c9582f 3 j)
def qq0 (j : Nat) : Bool := dagCheckNodeF (m 519) (g 519) (hintBounds qqW (qqZ j)) 27 (dagTraceF (m 519) (s 519) 8 qqX) qqY j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qq1 : ∀ j, 0 ≤ j → j < 27 → qq0 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qq2 : cert 519 :=
  lowerFull (kc qc2 (kc qdp (kc qdw (kc qdx (kc qdy (kc qdF (kc qdG (kc qdH (kc qdO (kc qdP (kc qdQ (kc qdR (kc qdT (kc qd0 (kc qd1 (kc qd2 (kc qd3 (kc qef (kc qem (kc qep (kc qeq (kc qkc (kc qeZ (kc qfp (kc qgd (kc qp1 (kb0))))))))))))))))))))))))))) (by decide +kernel) qq1

theorem qq3 : cert 520 :=
  lowerAlias qcN (by decide +kernel) qq2
theorem qq4 : cert 521 :=
  lowerAlias qbM (by decide +kernel) qq2
theorem qq5 : cert 522 :=
  lowerAlias qbQ (by decide +kernel) qq2
theorem qq6 : cert 523 :=
  lowerAlias qaX (by decide +kernel) qkk
theorem qq7 : cert 524 :=
  lowerAlias qaO (by decide +kernel) qnR
theorem qq8 : cert 525 :=
  lowerAlias qbk (by decide +kernel) qhi
def qq9 : List (Nat × List Nat × Nat × Nat) := [e 34, e 40, e 50, e 51, e 52, e 53, e 54, e 55, e 56, e 57, e 58, e 59, e 60, e 484, e 61, e 404, e 440, e 445, e 523, e 447, e 524, e 419, e 91, e 92, e 525, e 105, e 131, e 487, e 489]
def qra : Nat → Nat × Nat := unpackForestF 0xfd749e1956ac1b8c8d40000da362a2e0c934b2a959570000568ecc248a025ada682971d05c000005230655042ccb460ac1b28494b2ac256a501fc31881ad558415d2588540729a0b468630568deb26e0000ac93d6506b8b5592f 6 11
def qrb : Nat → Nat → Option Nat := hashLinksTagF (m 526) (s 526) 8 43 (unpackF 0xe1cd90f353f09012a5065bf4e11b971e240d320d65a 4) (dagTraceF (m 526) (s 526) 8 qra)
def qrc (j : Nat) : Nat := unpackF 0xfe0248046216c161049ffc1c4556f0c127ff847445a423823d211c055d08640a4843115fc0609a0201049cf0053b120024000c004a09e0000000 29 (unpackF 0xf3d470212cb061a91502311976c86150c72b860ceb1 4 j)
def qrd (j : Nat) : Bool := dagCheckNodeF (m 526) (g 526) (hintBounds qq9 (qrc j)) 43 (dagTraceF (m 526) (s 526) 8 qra) qrb j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qre : ∀ j, 0 ≤ j → j < 43 → qrd j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrf : cert 526 :=
  lowerFull (kc qdT (kc qd5 (kc qef (kc qeg (kc qeh (kc qei (kc qej (kc qek (kc qel (kc qem (kc qen (kc qeo (kc qep (kc qpT (kc qeq (kc qnr (kc qoB (kc qoM (kc qq6 (kc qoO (kc qq7 (kc qnS (kc qe0 (kc qe1 (kc qq8 (kc qfq (kc qge (kc qp2 (kc qp4 (kb0)))))))))))))))))))))))))))))) (by decide +kernel) qre

theorem qrg : cert 527 :=
  lowerAlias qbM (by decide +kernel) qrf
theorem qrh : cert 528 :=
  lowerAlias qaj (by decide +kernel) qq2
theorem qri : cert 529 :=
  lowerAlias qcQ (by decide +kernel) qq2
theorem qrj : cert 530 :=
  lowerAlias qcN (by decide +kernel) qrf
theorem qrk : cert 531 :=
  lowerAlias qcQ (by decide +kernel) qrf
theorem qrl : cert 532 :=
  lowerAlias qaj (by decide +kernel) qrf
theorem qrm : cert 533 :=
  lowerAlias qbM (by decide +kernel) qp1
def qrn : List (Nat × List Nat × Nat × Nat) := [e 22, e 23, e 24, e 25, e 26, e 27, e 28, e 29, e 30, e 31, e 32, e 34, e 35, e 36, e 37, e 38, e 40, e 275, e 236, e 89, e 90, e 104, e 130, e 533, e 486]
def qro : Nat → Nat × Nat := unpackForestF 0xe092413645c6aaf0112c8954b3542408cc64f00000564553b4940cd92e63225a4a726a8f6129702219846b86a800002322a318144b296b20e898a8ae3453348f6449a811d4a86c4b28ec88e2cdaaa603c1c4a870d10a926d983697694f68ea452d0ca3819059228e165a2d64657b476b811471a525937424b85449800002c836446b576d126da330355444b47255c00003da4b020a800001eda39b844a046c00000f1af41250ac08c964b441a20784a5c075668e8352a4ea54bb089540f2d5a29803c00000a6920381e10a4824094000021db63034d000006cd11ec1d12346918b4124ededaad223aa4490b2d54000046a540925b64914e62fd603c4b6af580f6d5aa8481f00000889581d1a31c54a46ca00000cca500000392a6000fdedab8f364448ac0000000000482d4b276f611d892b049372a2557c052b1a507b46266c812d15f11c25b555c474aa8f0251d2e03600000960b471231db54440b400001982300000000006a911ec232203d0000038d192da38000044079648f40000220561c4ac14921ec1b99a4b7b06c00001541e4895a3e8a800001011a1ab44096aa828e2a5aa1525588078968e92c2595235888a9624e691aea584a000006a950992d2e2367b46c00000391e80000 8 11
def qrp : Nat → Nat → Option Nat := hashLinksTagF (m 534) (s 534) 8 194 (unpackF 0xcdf80b460b3191c319b0218af4eb3c58a78d8eca91622fea2bef0a2625200d207d00af04d1dafab1d3090c10a0092d8a7f80024ff67a2a0695f0901f79600ced99f1422f38f8460f91603002dc07701906b686602b009092306a29a02401589090 4) (dagTraceF (m 534) (s 534) 8 qro)
def qrq (j : Nat) : Nat := unpackF 0x3f0890158448a8923ffc41360590a9a880468040225b86128dc22056e1020b404a67f81b2c440a0408040005012553804a3d000957e000000 25 (unpackF 0x800000200042100d4a50b00060480001800048008500000286000c031800320000500602000118060000001c0010000000020000e40008400860094c348000400c97a4c000000200e0045e418002504042008108806000400300248000001ea010205000900065501002000010004038e00106200080180e0 5 j)
def qrr (j : Nat) : Bool := dagCheckNodeF (m 534) (g 534) (hintBounds qrn (qrq j)) 194 (dagTraceF (m 534) (s 534) 8 qro) qrp j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrs : ∀ j, 0 ≤ j → j < 194 → qrr j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrt : cert 534 :=
  lowerFull (kc qdp (kc qdw (kc qdx (kc qdy (kc qdF (kc qdG (kc qdH (kc qdO (kc qdP (kc qdQ (kc qdR (kc qdT (kc qd0 (kc qd1 (kc qd2 (kc qd3 (kc qd5 (kc qkc (kc qiT (kc qeY (kc qeZ (kc qfp (kc qgd (kc qrm (kc qp1 (kb0)))))))))))))))))))))))))) (by decide +kernel) qrs

theorem qru : cert 535 :=
  lowerAlias qbQ (by decide +kernel) qrt
theorem qrv : cert 536 :=
  lowerAlias qbQ (by decide +kernel) qrf
theorem qrw : cert 537 :=
  lowerAlias qaj (by decide +kernel) qrt
theorem qrx : cert 538 :=
  lowerAlias qcQ (by decide +kernel) qrt
theorem qry : cert 539 :=
  lowerAlias qcu (by decide +kernel) qkk
def qrz : List (Nat × List Nat × Nat × Nat) := [e 40, e 194]
def qrA : Nat → Nat × Nat := unpackForestF 0x7f151692d502ca05b44b680f00005069452a80ed1465088e0d1f2a42544898e0b00001124 5 10
def qrB : Nat → Nat → Option Nat := hashLinksTagF (m 540) (s 540) 6 20 (unpackF 0xce4ed990ed02536cc70a 4) (dagTraceF (m 540) (s 540) 6 qrA)
def qrC (j : Nat) : Nat := unpackF 0x4300000000 2 j
def qrD (j : Nat) : Bool := dagCheckNodeF (m 540) (g 540) (hintBounds qrz (qrC j)) 20 (dagTraceF (m 540) (s 540) 6 qrA) qrB j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrE : ∀ j, 0 ≤ j → j < 20 → qrD j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrF : cert 540 :=
  lowerFull (kc qd5 (kc qhV (kb0))) (by decide +kernel) qrE

def qrG : List (Nat × List Nat × Nat × Nat) := [e 431, e 6, e 40, e 50, e 51, e 52, e 53, e 54, e 55, e 56, e 57, e 58, e 59, e 60, e 207, e 415, e 484, e 61, e 440, e 445, e 433, e 434, e 539, e 91, e 92, e 105, e 131, e 540, e 487, e 489]
def qrH : Nat → Nat × Nat := unpackForestF 0x2b03c00001b03e5e92ddb4f04572015c845b0003f00002b244d4915f1568c4d0000034552c95c400914a56000024a34768df3b477cd29781e5e49d0244ac51349442a8d32a3076d1c0000000011347ce11cf04ec491ab92e000020244ce8fd794f6c4977a34ce95d82353095ad450305302b465e93d4954b2578e0448cd59da4fae1509127429723456de0d0c356ced2f3846244bc00007c51aba3542573392e3116ab94ed8911da4b768ed6234ce0554b475e4bd134b5e8d6093c3c5341345b2974c35ace8dd584c8a0d14b4b6c9390344ce55ab35052558f23e1413121243099800005e4d4000000002f1347cd194a3e845ba6345ce91c135d 7 11
def qrI : Nat → Nat → Option Nat := hashLinksTagF (m 541) (s 541) 8 111 (unpackF 0x4052436d7039c20758a00c53e8ed4691008e4110abae6c99eade132dd481ee404405279d9f9898f3313ebe3dd8c9a2d9efd00600e64f2ca 4) (dagTraceF (m 541) (s 541) 8 qrH)
def qrJ (j : Nat) : Nat := unpackF 0x378212008408d82200a16cc4218ce7c80463d00648837419002bd04410a441021edf01508b4405222df0080204402002180080005400b2c48002a807000a209d000889f40000000 30 (unpackF 0x2554800014401980a0006c02520000a0200077ac050004900145281a0291800012d000067b84029471480a03014c2816001400680030020580120181200000309509 5 j)
def qrK (j : Nat) : Bool := dagCheckNodeF (m 541) (g 541) (hintBounds qrG (qrJ j)) 111 (dagTraceF (m 541) (s 541) 8 qrH) qrI j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrL : ∀ j, 0 ≤ j → j < 111 → qrK j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrM : cert 541 :=
  lowerFull (kc qog (kc qc3 (kc qd5 (kc qef (kc qeg (kc qeh (kc qei (kc qej (kc qek (kc qel (kc qem (kc qen (kc qeo (kc qep (kc qie (kc qnI (kc qpT (kc qeq (kc qoB (kc qoM (kc qoi (kc qoj (kc qry (kc qe0 (kc qe1 (kc qfq (kc qge (kc qrF (kc qp2 (kc qp4 (kb0))))))))))))))))))))))))))))))) (by decide +kernel) qrL

theorem qrN : cert 542 :=
  lowerAlias qbM (by decide +kernel) qrM
theorem qrO : cert 543 :=
  lowerAlias qcN (by decide +kernel) qrM
theorem qrP : cert 544 :=
  lowerAlias qcN (by decide +kernel) qrt
theorem qrQ : cert 545 :=
  lowerAlias qba (by decide +kernel) qkk
def qrR : List (Nat × List Nat × Nat × Nat) := [e 4, e 22, e 23, e 24, e 25, e 26, e 27, e 28, e 29, e 30, e 31, e 32, e 34, e 35, e 36, e 37, e 38, e 40, e 52, e 416, e 275, e 545, e 89, e 90, e 104, e 130, e 533, e 486]
def qrS : Nat → Nat × Nat := unpackForestF 0x3656a2c0b293474f0aaa4128bdad000001b0ccf296885ae290174c068c04806d2d1504a4a68e6a9293da39a9321a08cde900651aa784700000d097800000184d640685e118d82245134686941a569e4320da400246118d6cfc9c2e0541b0c91e90118a40000046240369093da5b3944460905c4c1e5aea794a49684f2920d4a5290476e070588c93d25000002a08cd05293d192f8344a696000fc352d369468c696000013c96a794b6e244049006c2b2183a1b6b4d04c220981b0450c028fa11898900dc5a6e2705c0f17496b60446b0680000175192782d7e4a0000010c1b000001b465188c9a02505a324f0aedc5286d18000006d294924f23ca6341224a4940000180983ca3221089185282022178158c6be9e0dc35202504648068c40d4f81a3903d00000f6111a0993735e1f4642011160912783f2f094f2521a1253ea4a8f46000000d5a5a31308c8bea4119749bc624a 8 11
def qrT : Nat → Nat → Option Nat := hashLinksTagF (m 546) (s 546) 8 143 (unpackF 0x123dc30a672154f7b61ce76060ef8720321d73ba180963dad09160463b004ced2ce30d8d4d59ac0dcc6acce70569090a3b251c02fb6a03211a15a913b0706a6354a575a407b435b 4) (dagTraceF (m 546) (s 546) 8 qrS)
def qrU (j : Nat) : Nat := unpackF 0xfc08900aa089148908fff8809b034008d00400896e208a9a80c0956f0a0940e082050f080416804299fd04194230200844020002301800020159623010954f00a1168008100a006040800251e8002056f000957f0000000 28 (unpackF 0x10014080011530480a0219f0000a100000025c9492d000002600005c040001235842135a40496e07e2095028d42de0040000000f10060481d5780007a000b2600034096800f01809544f303c00001400000701800001e05588c 5 j)
def qrV (j : Nat) : Bool := dagCheckNodeF (m 546) (g 546) (hintBounds qrR (qrU j)) 143 (dagTraceF (m 546) (s 546) 8 qrS) qrT j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrW : ∀ j, 0 ≤ j → j < 143 → qrV j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qrX : cert 546 :=
  lowerFull (kc qc1 (kc qdp (kc qdw (kc qdx (kc qdy (kc qdF (kc qdG (kc qdH (kc qdO (kc qdP (kc qdQ (kc qdR (kc qdT (kc qd0 (kc qd1 (kc qd2 (kc qd3 (kc qd5 (kc qeh (kc qnJ (kc qkc (kc qrQ (kc qeY (kc qeZ (kc qfp (kc qgd (kc qrm (kc qp1 (kb0))))))))))))))))))))))))))))) (by decide +kernel) qrW

theorem qrY : cert 547 :=
  lowerAlias qbQ (by decide +kernel) qrX
theorem qrZ : cert 548 :=
  lowerAlias qcQ (by decide +kernel) qrX
theorem qr0 : cert 549 :=
  lowerAlias qbM (by decide +kernel) qrt
theorem qr1 : cert 550 :=
  lowerAlias qaj (by decide +kernel) qrX
theorem qr2 : cert 551 :=
  lowerAlias qcQ (by decide +kernel) qrM
theorem qr3 : cert 552 :=
  lowerAlias qaj (by decide +kernel) qrM
theorem qr4 : cert 553 :=
  lowerAlias qcN (by decide +kernel) qrX
theorem qr5 : cert 554 :=
  lowerAlias qbQ (by decide +kernel) qrM
theorem qr6 : cert 555 :=
  lowerAlias qbM (by decide +kernel) qrX
theorem qr7 : cert 556 :=
  lowerAlias qaH (by decide +kernel) qkF
def qr8 : List (Nat × List Nat × Nat × Nat) := [e 1, e 2, e 286, e 556, e 288]
def qr9 : Nat → Nat × Nat := unpackForestF 0x6088b1100005d40a88350e6a24803f0a9181502161834000114c00003c34b05869024120000b8680002a9cd541aa9354c4a2a5431 5 10
def qsa : Nat → Nat → Option Nat := hashLinksTagF (m 557) (s 557) 6 28 (unpackF 0xc003860493f10e0347a0d0463016 4) (dagTraceF (m 557) (s 557) 6 qr9)
def qsb (j : Nat) : Nat := unpackF 0x4400f0000000000000000000000000 5 j
def qsc (j : Nat) : Bool := dagCheckNodeF (m 557) (g 557) (hintBounds qr8 (qsb j)) 28 (dagTraceF (m 557) (s 557) 6 qr9) qsa j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsd : ∀ j, 0 ≤ j → j < 28 → qsc j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qse : cert 557 :=
  lowerFull (kc qcY (kc qcZ (kc qkF (kc qr7 (kc qkH (kb0)))))) (by decide +kernel) qsd

theorem qsf : cert 558 :=
  lowerAlias qbQ (by decide +kernel) qse
def qsg : List (Nat × List Nat × Nat × Nat) := [e 31, e 32, e 37, e 58, e 59, e 61, e 391, e 392]
def qsh : Nat → Nat × Nat := unpackForestF 0x2893fa4600008537ca3315d00014138f2ed347003f78d611ad042a26f18deaaed03aa48f709fda50000a46f451e81b6934849b597621b7b46 5 10
def qsi : Nat → Nat → Option Nat := hashLinksTagF (m 559) (s 559) 7 30 (unpackF 0x2e08e505930d5c521c4c7002f57853 4) (dagTraceF (m 559) (s 559) 7 qsh)
def qsj (j : Nat) : Nat := unpackF 0xff00 8 (unpackF 0x325fdee3 1 j)
def qsk (j : Nat) : Bool := dagCheckNodeF (m 559) (g 559) (hintBounds qsg (qsj j)) 30 (dagTraceF (m 559) (s 559) 7 qsh) qsi j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsl : ∀ j, 0 ≤ j → j < 30 → qsk j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsm : cert 559 :=
  lowerFull (kc qdQ (kc qdR (kc qd2 (kc qen (kc qeo (kc qeq (kc qm2 (kc qm3 (kb0))))))))) (by decide +kernel) qsl

theorem qsn : cert 560 :=
  lowerAlias qae (by decide +kernel) qsm
def qso : List (Nat × List Nat × Nat × Nat) := [e 10, e 11, e 13, e 14, e 42, e 43, e 44, e 45, e 46, e 47, e 48, e 49, e 62, e 63, e 64, e 65, e 66, e 67, e 68, e 69, e 444, e 98, e 115, e 116, e 558, e 560, e 344, e 359, e 360, e 364, e 368, e 381, e 399, e 401, e 385, e 413, e 436, e 459, e 469, e 470]
def qsp : Nat → Nat × Nat := unpackForestF 0x34a2245482af64f2129ac6ed28cbd7a0a980009eaf015e12d9d54007f3dbc000245500013d54a31c15f28df097e7b1c3575ea4b1880000000 5 10
def qsq : Nat → Nat → Option Nat := hashLinksTagF (m 561) (s 561) 9 30 (unpackF 0xb05ee0b770d17112040d17ec1a9c00 4) (dagTraceF (m 561) (s 561) 9 qsp)
def qsr (j : Nat) : Nat := unpackF 0xf3fee00000c0072d4d4c0c02c60ff0000695edf300026d0555000029455a00000c05ff0000005dd70000000000 40 (unpackF 0x211643216027368101053626473300 4 j)
def qss (j : Nat) : Bool := dagCheckNodeF (m 561) (g 561) (hintBounds qso (qsr j)) 30 (dagTraceF (m 561) (s 561) 9 qsp) qsq j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qst : ∀ j, 0 ≤ j → j < 30 → qss j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsu : cert 561 :=
  lowerFull (kc qc7 (kc qc8 (kc qda (kc qdb (kc qd7 (kc qd8 (kc qd9 (kc qea (kc qeb (kc qec (kc qed (kc qee (kc qer (kc qes (kc qet (kc qeu (kc qev (kc qew (kc qex (kc qey (kc qoL (kc qfd (kc qfM (kc qfN (kc qsf (kc qsn (kc qlZ (kc qmq (kc qmr (kc qmv (kc qmz (kc qmM (kc qnm (kc qno (kc qmW (kc qnG (kc qor (kc qpi (kc qpy (kc qpz (kb0))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qst

theorem qsv : cert 562 :=
  lowerAlias qbM (by decide +kernel) qsu
theorem qsw : cert 563 :=
  lowerAlias qcN (by decide +kernel) qsu
def qsx : List (Nat × List Nat × Nat × Nat) := [e 29, e 31, e 32, e 37, e 42, e 44, e 46, e 56, e 59, e 63, e 66, e 95, e 97, e 104, e 105, e 107, e 124, e 140, e 142, e 144, e 145, e 198, e 212, e 216, e 504]
def qsy : Nat → Nat × Nat := unpackForestF 0x1f800248f133 3 10
def qsz : Nat → Nat → Option Nat := hashLinksTagF (m 564) (s 564) 9 4 (unpackF 0x5023 4) (dagTraceF (m 564) (s 564) 9 qsy)
def qsA (j : Nat) : Nat := unpackF 0xfffc0000000028817fa00a42f 25 j
def qsB (j : Nat) : Bool := dagCheckNodeF (m 564) (g 564) (hintBounds qsx (qsA j)) 4 (dagTraceF (m 564) (s 564) 9 qsy) qsz j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsC : ∀ j, 0 ≤ j → j < 4 → qsB j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsD : cert 564 :=
  lowerFull (kc qdO (kc qdQ (kc qdR (kc qd2 (kc qd7 (kc qd9 (kc qeb (kc qel (kc qeo (kc qes (kc qev (kc qfa (kc qfc (kc qfp (kc qfq (kc qfy (kc qf1 (kc qgz (kc qgB (kc qgD (kc qgE (kc qh5 (kc qip (kc qit (kc qqB (kb0)))))))))))))))))))))))))) (by decide +kernel) qsC

theorem qsE : cert 565 :=
  lowerAlias qcN (by decide +kernel) qsD
theorem qsF : cert 566 :=
  lowerAlias qbM (by decide +kernel) qsD
theorem qsG : cert 567 :=
  lowerAlias qcQ (by decide +kernel) qsD
theorem qsH : cert 568 :=
  lowerAlias qbQ (by decide +kernel) qsD
theorem qsI : cert 569 :=
  lowerAlias qaj (by decide +kernel) qsD
theorem qsJ : cert 570 :=
  lowerAlias qbp (by decide +kernel) qkF
theorem qsK : cert 571 :=
  lowerAlias qac (by decide +kernel) qkO
def qsL : List (Nat × List Nat × Nat × Nat) := [e 22, e 47, e 48, e 49, e 50, e 57, e 60, e 61, e 570, e 571]
def qsM : Nat → Nat × Nat := unpackForestF 0x4823d834530000095a5605c60208330000001c581fc5a8db5c8eb47209334da3d2b4513c15a5d05b6a838950565d15bc513c2435a1f85a22c53a4b5624030388461835db684445b4dbba5720a3f0000022a565845f928230996095a5e1ba45a6a5420943208232ec5b2094f5925d8445a000009f35d0d148c5156c80365814638c5f20a3b00000000001896c1416cb6c5743a4f2092bb235a2084b50b4d7f234223445534359150028547ca562f35a1a0448345722c5fb2a5d0d1445d15338a4e1ba4db58442093f553476f16c928270000038a56289605eb5620847000008ec574f06c5d357479245905300000688365da34b7136000002f24620923591525d35d6aa38c535f22c57c51362081b5d0532083fb2356aa1346aa34000008334a5ec56000004485495b5a39b5a2094b0000043a47064649125d000002083b8305ab6846b68542f2562f3568d1508e9462092fb0a46592539894c8a34b2403c2094738946b092420827b982c12d689f13f20b4b9282b43a4b5ea5a8a3435f1549894645b45ac35720a33302458eb572b4594782805c5881356812352cb5ead4578bb579d1606ec545e843181468345f969545ec5abc3541813e22c5b0d13f20b4f00000c595c7786c000005905fbba5f9825d5915300000273575745f5eb5a5845720b43bbb569f34bb584820843a295c000000d3455745bac45768b4f00000479285d35fbfa44a19300000038b5f4782438b579282f000009f34798c5f20a3745a4d2ab4320a4745a5d2ea468d35c000009c26c36a4620a4f20b47753582081f6106c2082b000008d0507235483130208175e9435534fa3356ac45b2ab472ea5600000b685681c6c4824d38c57ae06c00000ac0460000037b6ca73606626c1285c5d34b6a9385f96cb6c5bae36c6884620a4387a566a8341a3443885643a43c835f8313cc5134982515915c50b455915e36a56ac036b22562ab4fa31524195db684c658448824db0a562093739b560225c00000581568b83659b45208136aa3557457bfb448e9362c35c7335cb0b561f94c00000ca34800000a303800000b68244da4db71468b856bc46c3883620a4b989563525e50b41bbc562c952b10548335ab682c47a4cc835771a452ec57c394c95b562093b000008b956c4344ad45f6b16c2092747a441ba5d2082f57453aa23481b6c0001fac34f208379626c9d0608345b0000019c6c50b4909a6cc80561446c45836b6c535d35bba15498c5738956200440000045a452ab4b0000000000ca244c53573c45a22a46ac3476205438b4747a465925f2986c8a34fb685cb0928989441185c2084f2415a29c6c94356be24dc5d681f9405d3470825230a4d5ea5640a565534b6eb645d3539f1376a9346f16028b6c0000000000b6c5f8a3475ea579f147a3034 9 11
def qsN : Nat → Nat → Option Nat := hashLinksTagF (m 572) (s 572) 8 405 (unpackF 0x60867021b9e19aaa8d6f055307f98c0faf6e42475c7f0f180be40027959e74bdd7285e0cfbb995530b073c905d1910ddd0f29632290e8962002096cd00ff086fc68bd8cf53a87cc2afccdb71d989a358b544980b22f7e6ceed06908fe80d82b8b003807f710c60d03e0b0f9aef6e19028f87af200e7fe542950d0c5c0f0fc60383dd2cff373b5596105882876e6e1750664b67dbc3b502010709fd8ebe503bf339f4ce60f607131c5bb58ccf404751d6574ded083008d5ad91ed55c3c6f12662a642d18991b0f00132a4 4) (dagTraceF (m 572) (s 572) 8 qsM)
def qsO (j : Nat) : Nat := unpackF 0x3fdf5f8f7ddbf13800 10 (unpackF 0x14088221b09144a272262090472183491109289c024430c044e409411212210212046441040c5628a28840900460801548a07248247309201148948a42a05a16a252490202408271451401c5048405301a40a0800320c201144d25048120c4424d247248d48a45222248049006de88202408110341481421492c2906149048085048048805024020044a61a4024832101500900920004524 3 j)
def qsP (j : Nat) : Bool := dagCheckNodeF (m 572) (g 572) (hintBounds qsL (qsO j)) 405 (dagTraceF (m 572) (s 572) 8 qsM) qsN j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsQ : ∀ j, 0 ≤ j → j < 405 → qsP j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsR : cert 572 :=
  lowerFull (kc qdp (kc qec (kc qed (kc qee (kc qef (kc qem (kc qep (kc qeq (kc qsJ (kc qsK (kb0))))))))))) (by decide +kernel) qsQ

theorem qsS : cert 573 :=
  lowerAlias qcN (by decide +kernel) qsR
theorem qsT : cert 574 :=
  lowerAlias qak (by decide +kernel) qfH
def qsU : List (Nat × List Nat × Nat × Nat) := [e 439, e 431, e 6, e 43, e 44, e 48, e 51, e 56, e 58, e 59, e 61, e 338, e 445, e 92, e 574, e 131, e 208, e 259]
def qsV : Nat → Nat × Nat := unpackForestF 0x293e4972b4b80b80000000003f568ead0c525c84578a8ad3e41bf154 4 11
def qsW : Nat → Nat → Option Nat := hashLinksTagF (m 575) (s 575) 8 15 (unpackF 0x9489000007e602c 4) (dagTraceF (m 575) (s 575) 8 qsV)
def qsX (j : Nat) : Nat := unpackF 0x3e6b00742006b6019ec0000 18 (unpackF 0x900448200b 3 j)
def qsY (j : Nat) : Bool := dagCheckNodeF (m 575) (g 575) (hintBounds qsU (qsX j)) 15 (dagTraceF (m 575) (s 575) 8 qsV) qsW j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qsZ : ∀ j, 0 ≤ j → j < 15 → qsY j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qs0 : cert 575 :=
  lowerFull (kc qoA (kc qog (kc qc3 (kc qd8 (kc qd9 (kc qed (kc qeg (kc qel (kc qen (kc qeo (kc qeq (kc qlN (kc qoM (kc qe1 (kc qsT (kc qge (kc qil (kc qjE (kb0))))))))))))))))))) (by decide +kernel) qsZ

theorem qs1 : cert 576 :=
  lowerAlias qbQ (by decide +kernel) qs0
theorem qs2 : cert 577 :=
  lowerAlias qb9 (by decide +kernel) qhT
theorem qs3 : cert 578 :=
  lowerAlias qaK (by decide +kernel) qhT
def qs4 : List (Nat × List Nat × Nat × Nat) := [e 22, e 32, e 37, e 255, e 578]
def qs5 : Nat → Nat × Nat := unpackForestF 0x916093620de134000001f 3 11
def qs6 : Nat → Nat → Option Nat := hashLinksTagF (m 579) (s 579) 6 6 (unpackF 0xfb2405 4) (dagTraceF (m 579) (s 579) 6 qs5)
def qs7 (j : Nat) : Nat := unpackF 0x175881f 5 j
def qs8 (j : Nat) : Bool := dagCheckNodeF (m 579) (g 579) (hintBounds qs4 (qs7 j)) 6 (dagTraceF (m 579) (s 579) 6 qs5) qs6 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qs9 : ∀ j, 0 ≤ j → j < 6 → qs8 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qta : cert 579 :=
  lowerFull (kc qdp (kc qdR (kc qd2 (kc qju (kc qs3 (kb0)))))) (by decide +kernel) qs9

theorem qtb : cert 580 :=
  lowerAlias qcN (by decide +kernel) qta
def qtc : List (Nat × List Nat × Nat × Nat) := [e 4, e 22, e 27, e 29, e 30, e 32, e 34, e 37, e 38, e 39, e 255, e 40, e 51, e 52, e 54, e 56, e 59, e 484, e 577, e 89, e 130, e 489, e 580, e 256]
def qtd : Nat → Nat × Nat := unpackForestF 0x2d2e94665ad08d58933194238b46d991aa800000000000d334a6d16aa8d1d02b235726cd4910dab2247007e88dd11da257 4 11
def qte : Nat → Nat → Option Nat := hashLinksTagF (m 581) (s 581) 8 26 (unpackF 0x30e4725fe0001b1b6e6066f041 4) (dagTraceF (m 581) (s 581) 8 qtd)
def qtf (j : Nat) : Nat := unpackF 0xf180a8e994ff8015be0604ff01111600882f0048020020090016ef0011fb000000 24 (unpackF 0x632694610009212887825a979 4 j)
def qtg (j : Nat) : Bool := dagCheckNodeF (m 581) (g 581) (hintBounds qtc (qtf j)) 26 (dagTraceF (m 581) (s 581) 8 qtd) qte j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qth : ∀ j, 0 ≤ j → j < 26 → qtg j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qti : cert 581 :=
  lowerFull (kc qc1 (kc qdp (kc qdG (kc qdO (kc qdP (kc qdR (kc qdT (kc qd2 (kc qd3 (kc qd4 (kc qju (kc qd5 (kc qeg (kc qeh (kc qej (kc qel (kc qeo (kc qpT (kc qs2 (kc qeY (kc qgd (kc qp4 (kc qtb (kc qjB (kb0))))))))))))))))))))))))) (by decide +kernel) qth

def qtj : List (Nat × List Nat × Nat × Nat) := [e 32, e 44, e 45, e 46, e 49, e 51, e 56, e 59, e 66, e 83, e 93, e 95, e 97, e 100, e 107, e 108, e 126, e 130, e 140, e 141, e 142, e 145, e 156, e 171, e 489, e 212, e 233, e 256, e 258, e 265, e 294, e 299, e 312, e 313, e 339, e 341, e 346, e 347, e 573, e 397, e 576, e 492, e 581]
def qtk : Nat → Nat × Nat := unpackForestF 0x7f255cabe95c00195b 3 10
def qtl : Nat → Nat → Option Nat := hashLinksTagF (m 582) (s 582) 10 6 (unpackF 0x89de09 4) (dagTraceF (m 582) (s 582) 10 qtk)
def qtm (j : Nat) : Nat := unpackF 0x1fff80030002005fffffff80000000000 43 (unpackF 0x951 2 j)
def qtn (j : Nat) : Bool := dagCheckNodeF (m 582) (g 582) (hintBounds qtj (qtm j)) 6 (dagTraceF (m 582) (s 582) 10 qtk) qtl j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qto : ∀ j, 0 ≤ j → j < 6 → qtn j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qtp : cert 582 :=
  lowerFull (kc qdR (kc qd9 (kc qea (kc qeb (kc qee (kc qeg (kc qel (kc qeo (kc qev (kc qeM (kc qe2 (kc qfa (kc qfc (kc qff (kc qfy (kc qfz (kc qf3 (kc qgd (kc qgz (kc qgA (kc qgB (kc qgE (kc qgP (kc qha (kc qp4 (kc qip (kc qiK (kc qjB (kc qjD (kc qjW (kc qkZ (kc qk4 (kc qln (kc qlo (kc qlU (kc qlW (kc ql1 (kc ql2 (kc qsS (kc qne (kc qs1 (kc qqd (kc qti (kb0)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qto

theorem qtq : cert 583 :=
  lowerAlias qcQ (by decide +kernel) qtp
theorem qtr : cert 584 :=
  lowerAlias qcN (by decide +kernel) qtp
theorem qts : cert 585 :=
  lowerAlias qbM (by decide +kernel) qtp
theorem qtt : cert 586 :=
  lowerAlias qbQ (by decide +kernel) qtp
theorem qtu : cert 587 :=
  lowerAlias qbH (by decide +kernel) qdF
theorem qtv : cert 588 :=
  lowerAlias qa9 (by decide +kernel) qkF
theorem qtw : cert 589 :=
  lowerAlias qb7 (by decide +kernel) qkF
theorem qtx : cert 590 :=
  lowerAlias qbz (by decide +kernel) qhT
theorem qty : cert 591 :=
  lowerAlias qa9 (by decide +kernel) qhT
theorem qtz : cert 592 :=
  lowerAlias qbB (by decide +kernel) qnR
def qtA : List (Nat × List Nat × Nat × Nat) := [e 23, e 25, e 33, e 255, e 510, e 60, e 68, e 467, e 592]
def qtB : Nat → Nat × Nat := unpackForestF 0x997e55690980009090000896803f949b14be57b143857a657c53f956 4 10
def qtC : Nat → Nat → Option Nat := hashLinksTagF (m 593) (s 593) 7 16 (unpackF 0x2c40d01ca822de1b 4) (dagTraceF (m 593) (s 593) 7 qtB)
def qtD (j : Nat) : Nat := unpackF 0x20d6cc200ff80081ff388000214201044200 9 j
def qtE (j : Nat) : Bool := dagCheckNodeF (m 593) (g 593) (hintBounds qtA (qtD j)) 16 (dagTraceF (m 593) (s 593) 7 qtB) qtC j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qtF : ∀ j, 0 ≤ j → j < 16 → qtE j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qtG : cert 593 :=
  lowerFull (kc qdw (kc qdy (kc qdS (kc qju (kc qqH (kc qep (kc qex (kc qpq (kc qtz (kb0)))))))))) (by decide +kernel) qtF

theorem qtH : cert 594 :=
  lowerAlias qbQ (by decide +kernel) qtG
theorem qtI : cert 595 :=
  lowerAlias qct (by decide +kernel) qhT
def qtJ : List (Nat × List Nat × Nat × Nat) := [e 35, e 46, e 390, e 66, e 444, e 512, e 590, e 591, e 446, e 595, e 452, e 453]
def qtK : Nat → Nat × Nat := unpackForestF 0x13d6a4f199d82b00000294600001da47000004a5b000003a500d1519c646e16d9d646e96c003f051592d651216ddc564e1a95c565f59928567696db85300001d84b929180000335992864764d9d8576e94dd8476e95dd823301b1dc570b59800008b19930600a5164a456e97c00007616dda4b4b5980000951622d6a05154000050d9195656e17dd93510980d5657695c000041161dc556e15d89644a199d82f9359a2a6a4a1509050 7 11
def qtL : Nat → Nat → Option Nat := hashLinksTagF (m 596) (s 596) 8 75 (unpackF 0x11e0b090e05d63cbe615731064c01b0e1205e27f36098e2e093208eb0f42df520f907b49295 4) (dagTraceF (m 596) (s 596) 8 qtK)
def qtM (j : Nat) : Nat := unpackF 0xe4fc9ab678cf52f050000 12 (unpackF 0x1300600001054215055818046b1ab100400026a00002142802a16098 3 j)
def qtN (j : Nat) : Bool := dagCheckNodeF (m 596) (g 596) (hintBounds qtJ (qtM j)) 75 (dagTraceF (m 596) (s 596) 8 qtK) qtL j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qtO : ∀ j, 0 ≤ j → j < 75 → qtN j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qtP : cert 596 :=
  lowerFull (kc qd0 (kc qeb (kc qm1 (kc qev (kc qoL (kc qqJ (kc qtx (kc qty (kc qoN (kc qtI (kc qoT (kc qo0 (kb0))))))))))))) (by decide +kernel) qtO

def qtQ : List (Nat × List Nat × Nat × Nat) := [e 1, e 3, e 7, e 9, e 13, e 14, e 24, e 27, e 28, e 29, e 32, e 35, e 41, e 42, e 43, e 44, e 46, e 48, e 51, e 56, e 59, e 62, e 63, e 64, e 66, e 68, e 587, e 588, e 589, e 275, e 590, e 591, e 445, e 90, e 92, e 453, e 95, e 97, e 98, e 107, e 115, e 116, e 128, e 129, e 136, e 137, e 139, e 140, e 141, e 142, e 143, e 144, e 145, e 147, e 152, e 203, e 204, e 211, e 212, e 216, e 264, e 291, e 292, e 293, e 294, e 295, e 296, e 297, e 307, e 308, e 312, e 313, e 339, e 341, e 342, e 343, e 344, e 393, e 594, e 596]
def qtR : Nat → Nat × Nat := unpackForestF 0x3ca302d518276826500004916226ca6d660a2b1f1a426b66367082b9a99c24ae616600001ad9826aec255609f8456c0000113f089d88550cacc0000689a90d6022aeb35948b0b0564007e3361 6 11
def qtS : Nat → Nat → Option Nat := hashLinksTagF (m 597) (s 597) 10 36 (unpackF 0x3af40cd3d16d67520bad4809f7c0a589a1e8 4) (dagTraceF (m 597) (s 597) 10 qtR)
def qtT (j : Nat) : Nat := unpackF 0xe00e03bffcf001818000bffffe1ff0b000000000b0000ffffcf60018060090fc103eac7003838000100c0395fcf603838000100800e000c2401b8700000c018000c6121ba6000004010008040b9734000000000006520313f64000000000015c02ffb62000000000004a02fbfed0000000000049a71bf6200000000000401a9ba60000000000000726bbb6000000000000000211f50f0000000000000053f50f00000000000000000000 80 (unpackF 0x3a8c20082479607715c300d8b3400d6a48040589521eb 5 j)
def qtU (j : Nat) : Bool := dagCheckNodeF (m 597) (g 597) (hintBounds qtQ (qtT j)) 36 (dagTraceF (m 597) (s 597) 10 qtR) qtS j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qtV : ∀ j, 0 ≤ j → j < 36 → qtU j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qtW : cert 597 :=
  lowerFull (kc qcY (kc qc0 (kc qc4 (kc qc6 (kc qda (kc qdb (kc qdx (kc qdG (kc qdH (kc qdO (kc qdR (kc qd0 (kc qd6 (kc qd7 (kc qd8 (kc qd9 (kc qeb (kc qed (kc qeg (kc qel (kc qeo (kc qer (kc qes (kc qet (kc qev (kc qex (kc qtu (kc qtv (kc qtw (kc qkc (kc qtx (kc qty (kc qoM (kc qeZ (kc qe1 (kc qo0 (kc qfa (kc qfc (kc qfd (kc qfy (kc qfM (kc qfN (kc qf5 (kc qf6 (kc qgv (kc qgw (kc qgy (kc qgz (kc qgA (kc qgB (kc qgC (kc qgD (kc qgE (kc qgG (kc qgL (kc qia (kc qib (kc qio (kc qip (kc qit (kc qjV (kc qkW (kc qkX (kc qkY (kc qkZ (kc qk0 (kc qk1 (kc qk2 (kc qli (kc qlj (kc qln (kc qlo (kc qlU (kc qlW (kc qlX (kc qlY (kc qlZ (kc qna (kc qtH (kc qtP (kb0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qtV

theorem qtX : cert 598 :=
  lowerAlias qcN (by decide +kernel) qtW
theorem qtY : cert 599 :=
  lowerAlias qaj (by decide +kernel) qtp
theorem qtZ : cert 600 :=
  lowerAlias qaO (by decide +kernel) qkF
theorem qt0 : cert 601 :=
  lowerAlias qcN (by decide +kernel) qsm
def qt1 : List (Nat × List Nat × Nat × Nat) := [e 27, e 29, e 31, e 32, e 37, e 44, e 46, e 48, e 54, e 56, e 59, e 64, e 66, e 74, e 83, e 87, e 600, e 95, e 96, e 97, e 101, e 107, e 108, e 139, e 140, e 141, e 142, e 144, e 145, e 157, e 158, e 159, e 161, e 162, e 212, e 214, e 216, e 222, e 601, e 294, e 303, e 314, e 315, e 333, e 339, e 341, e 342, e 348, e 349, e 350, e 461, e 466, e 469, e 476]
def qt2 : Nat → Nat × Nat := unpackForestF 0x145bd0cc4180a13e829eecaf180a2bb764b0b21198b2b206dd0d5a9983b3056a2caa1d902b377642cafada8000003fb4aa8184000142b 5 10
def qt3 : Nat → Nat → Option Nat := hashLinksTagF (m 602) (s 602) 10 30 (unpackF 0x27a1c53706440f7a40b1bc6049d00 4) (dagTraceF (m 602) (s 602) 10 qt2)
def qt4 (j : Nat) : Nat := unpackF 0x3fff80006000009085af83da186b801411ffec61a4805507ff9102800044437fde7b000100019e1ff80004000245cbb0001000198e8f80000000064c3f00000000090c780000000000000 54 (unpackF 0x725924681237226519817640a5308 4 j)
def qt5 (j : Nat) : Bool := dagCheckNodeF (m 602) (g 602) (hintBounds qt1 (qt4 j)) 30 (dagTraceF (m 602) (s 602) 10 qt2) qt3 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt6 : ∀ j, 0 ≤ j → j < 30 → qt5 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qt7 : cert 602 :=
  lowerFull (kc qdG (kc qdO (kc qdQ (kc qdR (kc qd2 (kc qd9 (kc qeb (kc qed (kc qej (kc qel (kc qeo (kc qet (kc qev (kc qeD (kc qeM (kc qeQ (kc qtZ (kc qfa (kc qfb (kc qfc (kc qfg (kc qfy (kc qfz (kc qgy (kc qgz (kc qgA (kc qgB (kc qgD (kc qgE (kc qgQ (kc qgR (kc qgS (kc qgU (kc qgV (kc qip (kc qir (kc qit (kc qiz (kc qt0 (kc qkZ (kc qk8 (kc qlp (kc qlq (kc qlI (kc qlU (kc qlW (kc qlX (kc ql3 (kc ql4 (kc ql5 (kc qpk (kc qpp (kc qpy (kc qpF (kb0))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qt6

theorem qt8 : cert 603 :=
  lowerAlias qbQ (by decide +kernel) qt7
theorem qt9 : cert 604 :=
  lowerAlias qbM (by decide +kernel) qtW
theorem qua : cert 605 :=
  lowerAlias qaj (by decide +kernel) qt7
theorem qub : cert 606 :=
  lowerAlias qac (by decide +kernel) qcX
theorem quc : cert 607 :=
  lowerAlias qbj (by decide +kernel) qhT
theorem qud : cert 608 :=
  lowerAlias qbl (by decide +kernel) qnR
theorem que : cert 609 :=
  lowerAlias qcf (by decide +kernel) qnR
theorem quf : cert 610 :=
  lowerAlias qbM (by decide +kernel) qnR
theorem qug : cert 611 :=
  lowerAlias qcF (by decide +kernel) qnR
theorem quh : cert 612 :=
  lowerAlias qad (by decide +kernel) qhi
theorem qui : cert 613 :=
  lowerAlias qag (by decide +kernel) qhi
theorem quj : cert 614 :=
  lowerAlias qak (by decide +kernel) qhi
def quk : List (Nat × List Nat × Nat × Nat) := [e 29, e 44, e 56, e 64, e 173, e 612, e 613, e 614, e 107]
def qul : Nat → Nat × Nat := unpackForestF 0x10275d4000044dfd477d1ef50449d0170000d27007d03748dea50 4 10
def qum : Nat → Nat → Option Nat := hashLinksTagF (m 615) (s 615) 8 15 (unpackF 0x5701c5d7608b79b 4) (dagTraceF (m 615) (s 615) 8 qul)
def qun (j : Nat) : Nat := unpackF 0x3fe00 9 (unpackF 0x4ede 1 j)
def quo (j : Nat) : Bool := dagCheckNodeF (m 615) (g 615) (hintBounds quk (qun j)) 15 (dagTraceF (m 615) (s 615) 8 qul) qum j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qup : ∀ j, 0 ≤ j → j < 15 → quo j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem quq : cert 615 :=
  lowerFull (kc qdO (kc qd9 (kc qel (kc qet (kc qhi (kc quh (kc qui (kc quj (kc qfy (kb0)))))))))) (by decide +kernel) qup

theorem qur : cert 616 :=
  lowerAlias qbM (by decide +kernel) qmp
def qus : List (Nat × List Nat × Nat × Nat) := [e 0, e 606, e 7, e 27, e 29, e 32, e 42, e 44, e 46, e 54, e 56, e 59, e 62, e 64, e 66, e 72, e 74, e 76, e 78, e 607, e 608, e 609, e 610, e 611, e 173, e 95, e 97, e 107, e 136, e 137, e 139, e 140, e 141, e 142, e 143, e 144, e 145, e 211, e 212, e 216, e 220, e 222, e 223, e 225, e 615, e 291, e 292, e 293, e 294, e 307, e 308, e 309, e 311, e 312, e 313, e 314, e 315, e 317, e 318, e 319, e 320, e 339, e 341, e 342, e 343, e 356, e 365, e 366, e 369, e 616, e 395]
def qut : Nat → Nat × Nat := unpackForestF 0x9c4fe73612c9b4b154000036c60cad8252566ed154b544ed1c0000949a40000ec175095dfc96a326468d53724cb457548549495533455e5751a64171688c66d6950fa6c1e935592548d74cb4e471c05b565cd17d94d33147a15d229785956545525261405b7e3640000000004e09c000033165394722d42a9459cd6b035d22d49435522da96b4860950a34d92174ca4e84d340000ce577426022d24000096d76705644914b3540c1b48a668a576525a9c55cd3454a1748d713253a734b22599b8374c974003f4e11d3a476e1148b511613d2b459d15c8b71611b4183566d5000009c95a52540000225684c4dc000024177f156969167147221793145235a8934d1ed75393794977f25600000c84e1695c5c6122d785a4f0cd523570 7 11
def quu : Nat → Nat → Option Nat := hashLinksTagF (m 617) (s 617) 10 126 (unpackF 0x55e1059fe5b0c06febbf24e6b01648cd8453be7ab2276200a0a8cd44a6bb4148a027d0023262056469dc49366edc1a6bb9203a0800029968dbd3150338d987 4) (dagTraceF (m 617) (s 617) 10 qut)
def quv (j : Nat) : Nat := unpackF 0x19878004000001dffe300d00000a030034d8600e000000a6006da0bcfc003e841404f7f3100800000000046bee00f0004ffff0030c03ebe001f005a045ff944080000000002a7ba8078001bfff80030c0ffffff800048006f8041600000002030df80804000000040639e61838000000081547e41070000000182b0dc02040000000205639d042800100014021ff20078001400280097e00070001000518505c000600000000c084b80000002000001325f20000000000000168a4000000000000005b4800000000000000000 71 (unpackF 0x1299580000ec1880600d8eb08c021d4286c085b3c4021ec12316610de1002002447648155512c008040b0d00b165694c04b5ad6025f2335ceb1d94b59f2080c6006c0b22965d4f6b4c6f002cc532c4 5 j)
def quw (j : Nat) : Bool := dagCheckNodeF (m 617) (g 617) (hintBounds qus (quv j)) 126 (dagTraceF (m 617) (s 617) 10 qut) quu j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qux : ∀ j, 0 ≤ j → j < 126 → quw j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem quy : cert 617 :=
  lowerFull (kc qcX (kc qub (kc qc4 (kc qdG (kc qdO (kc qdR (kc qd7 (kc qd9 (kc qeb (kc qej (kc qel (kc qeo (kc qer (kc qet (kc qev (kc qeB (kc qeD (kc qeF (kc qeH (kc quc (kc qud (kc que (kc quf (kc qug (kc qhi (kc qfa (kc qfc (kc qfy (kc qgv (kc qgw (kc qgy (kc qgz (kc qgA (kc qgB (kc qgC (kc qgD (kc qgE (kc qio (kc qip (kc qit (kc qix (kc qiz (kc qiA (kc qiC (kc quq (kc qkW (kc qkX (kc qkY (kc qkZ (kc qli (kc qlj (kc qlk (kc qlm (kc qln (kc qlo (kc qlp (kc qlq (kc qls (kc qlt (kc qlu (kc qlv (kc qlU (kc qlW (kc qlX (kc qlY (kc qmh (kc qmw (kc qmx (kc qmA (kc qur (kc qnc (kb0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qux

theorem quz : cert 618 :=
  lowerAlias qcL (by decide +kernel) quy
theorem quA : cert 619 :=
  lowerAlias qbK (by decide +kernel) quy
theorem quB : cert 620 :=
  lowerAlias qcQ (by decide +kernel) qdw
theorem quC : cert 621 :=
  lowerAlias qbQ (by decide +kernel) qiS
theorem quD : cert 622 :=
  lowerAlias qcp (by decide +kernel) qhM
theorem quE : cert 623 :=
  lowerAlias qcp (by decide +kernel) qgm
def quF : List (Nat × List Nat × Nat × Nat) := [e 45, e 46, e 49, e 51, e 56, e 207, e 278]
def quG : Nat → Nat × Nat := unpackForestF 0x3f22f22b000b34 3 9
def quH : Nat → Nat → Option Nat := hashLinksTagF (m 624) (s 624) 7 5 (unpackF 0x1bb0b 4) (dagTraceF (m 624) (s 624) 7 quG)
def quI (j : Nat) : Nat := unpackF 0x1f0000067 7 j
def quJ (j : Nat) : Bool := dagCheckNodeF (m 624) (g 624) (hintBounds quF (quI j)) 5 (dagTraceF (m 624) (s 624) 7 quG) quH j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem quK : ∀ j, 0 ≤ j → j < 5 → quJ j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem quL : cert 624 :=
  lowerFull (kc qea (kc qeb (kc qee (kc qeg (kc qel (kc qie (kc qkl (kb0)))))))) (by decide +kernel) quK

theorem quM : cert 625 :=
  lowerAlias qbM (by decide +kernel) quL
theorem quN : cert 626 :=
  lowerAlias qcN (by decide +kernel) quL
theorem quO : cert 627 :=
  lowerAlias qbQ (by decide +kernel) qd0
theorem quP : cert 628 :=
  lowerAlias qbV (by decide +kernel) qd0
theorem quQ : cert 629 :=
  lowerAlias qcQ (by decide +kernel) qd0
theorem quR : cert 630 :=
  lowerAlias qbn (by decide +kernel) qkk
theorem quS : cert 631 :=
  lowerAlias qbr (by decide +kernel) qkk
theorem quT : cert 632 :=
  lowerAlias qco (by decide +kernel) qkk
theorem quU : cert 633 :=
  lowerAlias qcq (by decide +kernel) qkk
theorem quV : cert 634 :=
  lowerAlias qbh (by decide +kernel) qnR
theorem quW : cert 635 :=
  lowerAlias qbg (by decide +kernel) qnR
theorem quX : cert 636 :=
  lowerAlias qcd (by decide +kernel) qnR
theorem quY : cert 637 :=
  lowerAlias qcc (by decide +kernel) qnR
def quZ : List (Nat × List Nat × Nat × Nat) := [e 35, e 390, e 70, e 71, e 80, e 81, e 83, e 84, e 627, e 628, e 629, e 85, e 88, e 444, e 630, e 631, e 632, e 633, e 634, e 635, e 636, e 637, e 452, e 93, e 94, e 173, e 453]
def qu0 : Nat → Nat × Nat := unpackForestF 0x286f5350005d1c00003fa93d4dea8f536 3 10
def qu1 : Nat → Nat → Option Nat := hashLinksTagF (m 638) (s 638) 8 10 (unpackF 0xfe050a6584 4) (dagTraceF (m 638) (s 638) 8 qu0)
def qu2 (j : Nat) : Nat := unpackF 0x7c292cf4a379be11bcffc14082f8000000 27 (unpackF 0xb10429a 3 j)
def qu3 (j : Nat) : Bool := dagCheckNodeF (m 638) (g 638) (hintBounds quZ (qu2 j)) 10 (dagTraceF (m 638) (s 638) 8 qu0) qu1 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qu4 : ∀ j, 0 ≤ j → j < 10 → qu3 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qu5 : cert 638 :=
  lowerFull (kc qd0 (kc qm1 (kc qez (kc qeA (kc qeJ (kc qeK (kc qeM (kc qeN (kc quO (kc quP (kc quQ (kc qeO (kc qeR (kc qoL (kc quR (kc quS (kc quT (kc quU (kc quV (kc quW (kc quX (kc quY (kc qoT (kc qe2 (kc qe3 (kc qhi (kc qo0 (kb0)))))))))))))))))))))))))))) (by decide +kernel) qu4

def qu6 : List (Nat × List Nat × Nat × Nat) := [e 51, e 53, e 55, e 56, e 390, e 207, e 70, e 80, e 81, e 83, e 627, e 628, e 278, e 523, e 630, e 631, e 173, e 525]
def qu7 : Nat → Nat × Nat := unpackForestF 0xe0559692d48b546f473119344d27697410c29c0fd38000062854dc8482113f38133fa447da566cd51642866b544da4038d533b190ed3d5a26c059123a921f14e00001abd50ea0c2b24e662bb37d53d4125b41488c8a7c0b887aa29124d86a9fb9127e9f9c3546f05cfb04f9e1b3ee469c04819912f80a1d419a46a844911682d3584c42869ec96bc92a2a830f5488b456b9d2e1f0260ba49119479aa7db050c6a5800000ba25477540000165d516ea26702ee7eb4fb07f9faa9ef54e6a96e01175faa83e46e7ebbecd59982ec46446c03d10100d61d50c44e7eac00000000003c147d856fb11f9e933dd4a56032b44ea749cd3a4448e81a58f8ea0aebd65000013392b382d1754aaca48500f39e2d4fd37e74a99d4f7141a6244d9c05916110baa30604a702759c569f7256953ed28641813569aef8a44162887e0c1bc973801e000011105450213af5500000000036c1610c545a0ad5cd51869228a4410a9e6b4c8769d3812e14494ef4f736a2f303602828f711969ab4aa44e783dafd75481a73c55d2a6432912e7227bb54cea6d1d151b122ad35ad7eb5371513416697493587b18911082623354e78baa70939a25c275417a9ad8934eeaa3ac2e0c09cfb91363aa73b5412060e056a7e1f800009f866b00c400004e94d1bc88ef95093aa3601d88c8d91d521faa0e35575ea99a0b1ce9266e4450880b2910312139f54000009ad51681d71b5443c88e0d69c1ab73c3d2e88c2f4f749226035421a486d093c8182b24d9d28b6c113d80af3c343ac8ce01940000730351da92f4d5108a06bd450c0999d4e941aa7344f00000f751a381a3a254000000f92b5f2b38e4400000000fdc89a8000000000e0d50000040d3c438a3c3d50000032e540502cfb09d800a2d3551da6afb12e77aa381365807bcf0d6c09c4414c3a8291192a06a04e04e7d83600000769a2a354000009b8c39e171d54ee7a499cd5a70a2ac254d287daf5b501aa45040c5248dad516b22379227dc8faf4d9a7aa5c82456ca8000000000176427584cf790800003a654520a9fad51ab25673549d26a2853b36a880000d7c742813b7faa444167d82e6b4f968ab214547da4e0000059226be369fa77d20d4d61b336301c032d8928000058f54e783b8913138360a2461c02a77d505ea0a17547009ade08b9e92ce02e07c9a000009e1a38355c56a9afd5876a0e9632d7a9abad5120b62e934d7cb5119640b2422014738a8fb51c1fa173c2d9c28d53051a122137545a47526491681b3ee4d9f877ec06400000000000000ef4c5c1aecfd33eac897fd5258a7581345a0320000225aa7d14c700dad8910bb274c64495c88074d01e0b6763e000016c910861a1fa5417a6b41d50bb252d354ac028f7938489831354f62b5d20e6fd220ed36c48800000058a603c15fa0681893800003812dcdaba000030c0a2d01e1089751d51c01300000d7aadcf0e8020a2b015cbea9b00d0000039136e602511051de92800007da9687175e81a608403ac8a7c535c02b29354000013f0deb52213254e702800003502a00000d7ea93809bd9aa79e4e0c08c8e912ef223ee45e248989107732200000bb8882f5322d2252124e7ea81850921aa1f8241428c2152c172a2f54e7b89dcf15236a02e35400000e00d85ea0470404e6a95a051b12373c566f4620000068a639c5c 9 10
def qu8 : Nat → Nat → Option Nat := hashLinksTagF (m 639) (s 639) 8 507 (unpackF 0x45ccd4e8108560c4d726554d251087e109485f14715532714e873ba078403a3f8dee06a0ec3a39bd569d6ab8f23600444e7087134480c8b6aa61db8ae62858f6184478307d900cb3e101c4275e84530cad1788ed6f3696b81fd451c25a6d02dd2e01d00faf385497f998d74051b9315d5d5f06389ad690c60c3123608800a4d0fe00d02c2020ae24a9cf85c3c710089056704589a201e48532f800a650239d16df0d6ef4f7870c536e257068ffa73685c2200576daf319790d5ebd3bc0e35b9490006a60b2ea043759905a606ca925635741d50a016fd0ef007eeb064a36a005a304ca81e250dd35060ef23a1782540849db7ecc5f37afa07a59afe50ec 4) (dagTraceF (m 639) (s 639) 8 qu7)
def qu9 (j : Nat) : Nat := unpackF 0x30000000000000000000000000000000000000000000000000010690000000056cb64000600000000000000621b80000000000080000100000000000000008600000000000104002000000000040000021b000040000000400003089e4000100003025b00024323f00080000000000000000040000200000000000000000100080000000000000000000000000001000020904000000000000000000001000000000000000011b00047535f01140009d2000000860456200000004480010010400000000000000000000000004400000000200005cda4526d0000000100087400000004000000000000000400001060000000000000000000000000000004032cb000040000000000000000000000000800000003400001009fc00000000000000000000000000000000000000110000000000000010600000000000000000000000400870000000000816400000000000000004000810000000000000010001000400000021c01070000000010000000040000000008000000000000000000041c00000000000000000000000000000010004000001000001060000000000000002070000002080046c0008000000003049e40000009f40021000000010000081b4d000040000008000106002182050248b4000000000506d0000000010400000100000000000000000003816c00872081c00100004000000000000500000000000000000000000000000000102000000000860000000000000000010000001060000000000000042410000000000000000010000000000001400000000302080000000000000022ef00000000000044000100000000100000134d00000104040002d06d0000400c0004040010000000000000400000000000000e8bbc00000000002070000000000041c0000c000040010000036cb0000000060000000000000001070000000003c9e401010001800000050000000000000710000000000000000c00000000000000033690430c0010000440000005401000000000000d4b2c00000000400000cb2c00000000001400c96411450000000000081c00000000000010000400000000000000000000100004000010020400000000000000000000000000020e800040420740000000000404000100000000000014000000000000000000e25b80000000100000000000000000000000000000040027f0c9a4009d0000000000000000110021c025b0000000010000000000000400000000000000001800000000000000000000000000000000000000010000000100000002070000012cb0000010000000000000000000100c0fc0000080000000000000000000000000000000000000180000000000001040000000000000000000180001000000000000000000000000000000010000000000000b816c000600000000000000000000018000100000134d00000000400000000000000000004d7c20000cb6400000c824000000000cfc80000000200000000000000000000000000000096c2000004040000040002000000040000000420008000000050000000081040000000002040000000000211000000000000000000 18 j
def qva (j : Nat) : Bool := dagCheckNodeF (m 639) (g 639) (hintBounds qu6 (qu9 j)) 507 (dagTraceF (m 639) (s 639) 8 qu7) qu8 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvb : ∀ j, 0 ≤ j → j < 507 → qva j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvc : cert 639 :=
  lowerFull (kc qeg (kc qei (kc qek (kc qel (kc qm1 (kc qie (kc qez (kc qeJ (kc qeK (kc qeM (kc quO (kc quP (kc qkl (kc qq6 (kc quR (kc quS (kc qhi (kc qq8 (kb0))))))))))))))))))) (by decide +kernel) qvb

theorem qvd : cert 640 :=
  lowerAlias qaj (by decide +kernel) qvc
def qve : List (Nat × List Nat × Nat × Nat) := [e 439, e 24, e 26, e 28, e 29, e 35, e 36, e 41, e 43, e 44, e 48, e 51, e 53, e 55, e 56, e 390, e 207, e 620, e 63, e 64, e 68, e 70, e 71, e 80, e 81, e 82, e 83, e 84, e 85, e 86, e 87, e 88, e 621, e 493, e 622, e 90, e 92, e 93, e 94, e 173, e 613, e 98, e 106, e 107, e 114, e 117, e 132, e 135, e 149, e 150, e 196, e 200, e 623, e 209, e 228, e 229, e 230, e 231, e 208, e 252, e 253, e 264, e 615, e 295, e 322, e 323, e 325, e 326, e 344, e 625, e 626, e 364, e 367, e 370, e 381, e 393, e 638, e 639, e 640, e 522, e 527, e 529, e 530]
def qvf : Nat → Nat × Nat := unpackForestF 0x383f5ea0e05c0000000629664fc01fba37724e649d01ad52b727e64adc1bd5277256e4ec69b4f47 5 10
def qvg : Nat → Nat → Option Nat := hashLinksTagF (m 641) (s 641) 10 21 (unpackF 0xd8f00d4de0aba44ce3bc3 4) (dagTraceF (m 641) (s 641) 10 qvf)
def qvh (j : Nat) : Nat := unpackF 0x1fec7f8000200000000003fd8e2f90070c000c23080607c2720ff80841806000d02a86815c3188389e260f069aee77a821040184008423a8377a0420227c980000240000e48ef9cf7b000000040028759ac9fee000000000000354721ccc000000000000420cff3f000000000000000000000 83 (unpackF 0x6560022a7971483945813 4 j)
def qvi (j : Nat) : Bool := dagCheckNodeF (m 641) (g 641) (hintBounds qve (qvh j)) 21 (dagTraceF (m 641) (s 641) 10 qvf) qvg j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvj : ∀ j, 0 ≤ j → j < 21 → qvi j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvk : cert 641 :=
  lowerFull (kc qoA (kc qdx (kc qdF (kc qdH (kc qdO (kc qd0 (kc qd1 (kc qd6 (kc qd8 (kc qd9 (kc qed (kc qeg (kc qei (kc qek (kc qel (kc qm1 (kc qie (kc quB (kc qes (kc qet (kc qex (kc qez (kc qeA (kc qeJ (kc qeK (kc qeL (kc qeM (kc qeN (kc qeO (kc qeP (kc qeQ (kc qeR (kc quC (kc qqe (kc quD (kc qeZ (kc qe1 (kc qe2 (kc qe3 (kc qhi (kc qui (kc qfd (kc qfr (kc qfy (kc qfL (kc qfO (kc qgf (kc qgo (kc qgI (kc qgJ (kc qh3 (kc qh7 (kc quE (kc qim (kc qiF (kc qiG (kc qiH (kc qiI (kc qil (kc qjr (kc qjs (kc qjV (kc quq (kc qk0 (kc qlx (kc qly (kc qlA (kc qlB (kc qlZ (kc quM (kc quN (kc qmv (kc qmy (kc qmB (kc qmM (kc qna (kc qu5 (kc qvc (kc qvd (kc qq5 (kc qrg (kc qri (kc qrj (kb0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qvj

theorem qvl : cert 642 :=
  lowerAlias qcN (by decide +kernel) qvk
theorem qvm : cert 643 :=
  lowerAlias qbM (by decide +kernel) qvk
theorem qvn : cert 644 :=
  lowerAlias qbM (by decide +kernel) qcX
theorem qvo : cert 645 :=
  lowerAlias qbN (by decide +kernel) qhM
theorem qvp : cert 646 :=
  lowerAlias qae (by decide +kernel) qkk
theorem qvq : cert 647 :=
  lowerAlias qbK (by decide +kernel) qkk
theorem qvr : cert 648 :=
  lowerAlias qbK (by decide +kernel) qkO
def qvs : List (Nat × List Nat × Nat × Nat) := [e 23, e 35, e 39]
def qvt : Nat → Nat × Nat := unpackForestF 0x7c0 1 5
def qvu : Nat → Nat → Option Nat := hashLinksTagF (m 649) (s 649) 5 2 (unpackF 0x20 4) (dagTraceF (m 649) (s 649) 5 qvt)
def qvv (j : Nat) : Nat := unpackF 0x38 3 j
def qvw (j : Nat) : Bool := dagCheckNodeF (m 649) (g 649) (hintBounds qvs (qvv j)) 2 (dagTraceF (m 649) (s 649) 5 qvt) qvu j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvx : ∀ j, 0 ≤ j → j < 2 → qvw j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvy : cert 649 :=
  lowerFull (kc qdw (kc qd0 (kc qd4 (kb0)))) (by decide +kernel) qvx

theorem qvz : cert 650 :=
  lowerAlias qbM (by decide +kernel) qfH
theorem qvA : cert 651 :=
  lowerAlias qae (by decide +kernel) qfH
theorem qvB : cert 652 :=
  lowerAlias qbK (by decide +kernel) qfH
theorem qvC : cert 653 :=
  lowerAlias qbM (by decide +kernel) qrF
def qvD : List (Nat × List Nat × Nat × Nat) := [e 33, e 286, e 600, e 556, e 288, e 289, e 648]
def qvE : Nat → Nat × Nat := unpackForestF 0x9d0b858951a80f1b24200000240984816a5b518f8b050d241825b59420a0a91e104000036956374840c0ac862c9c241380820a930482b3584e6b0ac0c0fdaca751a389046d56d28a0ae8334700000b04d0fc288323f8a0784c93a8dab0c92500000d616819a5b694e6b0a80c8deac0f368322e4725cd681893b58267404838d0aac121324ca326ad6155b4a11b93e2105200001acab3685a4b4a2d415000001304200000d40fa8d1a000006b0840c0de29a135b46ab0ac000012c288301b7329a0c08c181d800002e073468e4000000000996ac3c50000000934d284a2e81522818810294b692240f9a8134823a286a224090d8a7000000000162d123c2622954b24aa4c494000017356260b40c51ec827450309d0a13a94484929ba321c6b400001b52b00000734820c91c00003534d9d0a200001acad468540626e0c05c1897800001268a24095b4213684e364b4d6d28189faba356d2b46e16800003585d0608e6e968181780000190524293a3c200324b0000126150dca3132440604e509145012032338a6b556138fda8d903e120b46c5581819ce95d0247c4c95a3ca6000005d0486e10a641ca5238194b4ae8f4000fb683e194ac00000191d81125 8 11
def qvF : Nat → Nat → Option Nat := hashLinksTagF (m 654) (s 654) 7 188 (unpackF 0xb942026a8f19bf0e2360b7cc09ec91190ce234850e44e5946d0055f92be3a0f6c40d0a70c798e074b1d04900060142de8f6623900c9a320b260634a4c0c0840f9057ce50c28d7bbbce05e15021810b6b61c559466ea8e8a095a8557940e3 4) (dagTraceF (m 654) (s 654) 7 qvE)
def qvG (j : Nat) : Nat := unpackF 0x200040000000010040c980000000016440800008010064c000000019000001910000800000c8801ec8011000c88000000000404080000800020001800044803064001000001900e5c80000000000000010000008020400012004000000080020400021f4c000000011000008000e40000000400b364c8002200000006c8010000007200c8000400390000011320001b00044000206c800000000002080000030180000c80 7 j
def qvH (j : Nat) : Bool := dagCheckNodeF (m 654) (g 654) (hintBounds qvD (qvG j)) 188 (dagTraceF (m 654) (s 654) 7 qvE) qvF j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvI : ∀ j, 0 ≤ j → j < 188 → qvH j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvJ : cert 654 :=
  lowerFull (kc qdS (kc qkF (kc qtZ (kc qr7 (kc qkH (kc qkO (kc qvr (kb0)))))))) (by decide +kernel) qvI

theorem qvK : cert 655 :=
  lowerAlias qae (by decide +kernel) qkF
def qvL : List (Nat × List Nat × Nat × Nat) := [e 0, e 40, e 288, e 655, e 236]
def qvM : Nat → Nat × Nat := unpackForestF 0x20d007f354c1e800327ab54 3 10
def qvN : Nat → Nat → Option Nat := hashLinksTagF (m 656) (s 656) 6 7 (unpackF 0xd98a0a0 4) (dagTraceF (m 656) (s 656) 6 qvM)
def qvO (j : Nat) : Nat := unpackF 0x3e000000 5 j
def qvP (j : Nat) : Bool := dagCheckNodeF (m 656) (g 656) (hintBounds qvL (qvO j)) 7 (dagTraceF (m 656) (s 656) 6 qvM) qvN j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvQ : ∀ j, 0 ≤ j → j < 7 → qvP j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvR : cert 656 :=
  lowerFull (kc qcX (kc qd5 (kc qkH (kc qvK (kc qiT (kb0)))))) (by decide +kernel) qvQ

theorem qvS : cert 657 :=
  lowerAlias qbM (by decide +kernel) qvR
def qvT : List (Nat × List Nat × Nat × Nat) := [e 24, e 41, e 43, e 44, e 48, e 90]
def qvU : Nat → Nat × Nat := unpackForestF 0x1f 1 5
def qvV : Nat → Nat → Option Nat := hashLinksTagF (m 658) (s 658) 6 2 (unpackF 0x9 4) (dagTraceF (m 658) (s 658) 6 qvU)
def qvW (j : Nat) : Nat := unpackF 0x3f 6 j
def qvX (j : Nat) : Bool := dagCheckNodeF (m 658) (g 658) (hintBounds qvT (qvW j)) 2 (dagTraceF (m 658) (s 658) 6 qvU) qvV j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvY : ∀ j, 0 ≤ j → j < 2 → qvX j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qvZ : cert 658 :=
  lowerFull (kc qdx (kc qd6 (kc qd8 (kc qd9 (kc qed (kc qeZ (kb0))))))) (by decide +kernel) qvY

theorem qv0 : cert 659 :=
  lowerAlias qbM (by decide +kernel) qvZ
def qv1 : List (Nat × List Nat × Nat × Nat) := [e 40, e 41, e 194, e 645]
def qv2 : Nat → Nat × Nat := unpackForestF 0xc40fe1e3521d 3 7
def qv3 : Nat → Nat → Option Nat := hashLinksTagF (m 660) (s 660) 6 6 (unpackF 0x85a33 4) (dagTraceF (m 660) (s 660) 6 qv2)
def qv4 (j : Nat) : Nat := unpackF 0xf000 4 j
def qv5 (j : Nat) : Bool := dagCheckNodeF (m 660) (g 660) (hintBounds qv1 (qv4 j)) 6 (dagTraceF (m 660) (s 660) 6 qv2) qv3 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qv6 : ∀ j, 0 ≤ j → j < 6 → qv5 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qv7 : cert 660 :=
  lowerFull (kc qd5 (kc qd6 (kc qhV (kc qvo (kb0))))) (by decide +kernel) qv6

def qv8 : List (Nat × List Nat × Nat × Nat) := [e 23, e 25, e 255, e 510, e 40, e 277]
def qv9 : Nat → Nat × Nat := unpackForestF 0xa4a82c03fc36 2 10
def qwa : Nat → Nat → Option Nat := hashLinksTagF (m 661) (s 661) 6 5 (unpackF 0x5c50 4) (dagTraceF (m 661) (s 661) 6 qv9)
def qwb (j : Nat) : Nat := unpackF 0x23ffe0 6 j
def qwc (j : Nat) : Bool := dagCheckNodeF (m 661) (g 661) (hintBounds qv8 (qwb j)) 5 (dagTraceF (m 661) (s 661) 6 qv9) qwa j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwd : ∀ j, 0 ≤ j → j < 5 → qwc j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwe : cert 661 :=
  lowerFull (kc qdw (kc qdy (kc qju (kc qqH (kc qd5 (kc qkk (kb0))))))) (by decide +kernel) qwd

theorem qwf : cert 662 :=
  lowerAlias qbM (by decide +kernel) qwe
theorem qwg : cert 663 :=
  lowerAlias qae (by decide +kernel) qmf
theorem qwh : cert 664 :=
  lowerAlias qbD (by decide +kernel) qmf
def qwi : List (Nat × List Nat × Nat × Nat) := [e 29, e 37, e 43, e 44, e 46, e 48, e 111, e 650, e 114, e 133]
def qwj : Nat → Nat × Nat := unpackForestF 0x3fdd00 2 6
def qwk : Nat → Nat → Option Nat := hashLinksTagF (m 665) (s 665) 8 3 (unpackF 0xe30 4) (dagTraceF (m 665) (s 665) 8 qwj)
def qwl (j : Nat) : Nat := unpackF 0x3fb0fc00 10 j
def qwm (j : Nat) : Bool := dagCheckNodeF (m 665) (g 665) (hintBounds qwi (qwl j)) 3 (dagTraceF (m 665) (s 665) 8 qwj) qwk j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwn : ∀ j, 0 ≤ j → j < 3 → qwm j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwo : cert 665 :=
  lowerFull (kc qdO (kc qd2 (kc qd8 (kc qd9 (kc qeb (kc qed (kc qfI (kc qvz (kc qfL (kc qgm (kb0))))))))))) (by decide +kernel) qwn

def qwp : List (Nat × List Nat × Nat × Nat) := [e 22, e 40, e 42, e 43, e 44, e 45, e 46, e 47, e 48, e 49, e 191, e 89, e 540, e 659]
def qwq : Nat → Nat × Nat := unpackForestF 0x3447106c9254165544246a545e529b469158245e543434575d5e781d365700009851003f794b0000795b782d2553781f6f64365a846000006f65000018524d6c19527a5a781e0442344b00007a563024782e3656355a7a578d50345b1654 6 10
def qwr : Nat → Nat → Option Nat := hashLinksTagF (m 666) (s 666) 8 47 (unpackF 0xcd5b0541b1412cc0c7209c326200e0dc9aaed00938f61e3 4) (dagTraceF (m 666) (s 666) 8 qwq)
def qws (j : Nat) : Nat := unpackF 0x3b50447cb5127f099f237c45e07fc000 14 (unpackF 0x67270707020725702840372125007002216020203237022 4 j)
def qwt (j : Nat) : Bool := dagCheckNodeF (m 666) (g 666) (hintBounds qwp (qws j)) 47 (dagTraceF (m 666) (s 666) 8 qwq) qwr j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwu : ∀ j, 0 ≤ j → j < 47 → qwt j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwv : cert 666 :=
  lowerFull (kc qdp (kc qd5 (kc qd7 (kc qd8 (kc qd9 (kc qea (kc qeb (kc qec (kc qed (kc qee (kc qhM (kc qeY (kc qrF (kc qv0 (kb0))))))))))))))) (by decide +kernel) qwu

theorem qww : cert 667 :=
  lowerAlias qbM (by decide +kernel) qwv
def qwx : List (Nat × List Nat × Nat × Nat) := [e 23, e 24, e 25, e 26, e 28, e 29, e 33, e 35, e 36, e 39, e 510, e 41, e 43, e 44, e 48, e 404, e 267, e 621, e 649, e 114, e 238]
def qwy : Nat → Nat × Nat := unpackForestF 0x2c8541890a4a425a0e48854501510a3a220d2683f8e59000006e92d1b5a00001b82c66192683b1606db82e1a9751b529a0dc805c160cc582b000014b4f160ed90544211de23a520b9e94688151b92e164dd481e528ed0a424e1914a43789094c57000018b6d000005a3f4c119f24094118003f3e901ba43480554a4b524b5492f52d1d492e3c1051856168de194a024c1204f701064a4a188e94c5b16d2c00000000000000000268335251e1846621b05b4742055482c4811db9464c139c84668171b1566cd6a2036789286046 7 11
def qwz : Nat → Nat → Option Nat := hashLinksTagF (m 668) (s 668) 8 91 (unpackF 0x5dd6cd917e088021b4614525d004c71141aab58645c000c0807efcad71df60d708168e0000e245811797b58662b 4) (dagTraceF (m 668) (s 668) 8 qwy)
def qwA (j : Nat) : Nat := unpackF 0x38c0404706516d1d85c0bc1e4620e23f0699b8348bc0fc4207a2303c4281e0fc0e8ca00000 21 (unpackF 0xa6000900003401b0440613670b6037830a41780662000b303d3616c44863440460daa0000153624d430d03406d 4 j)
def qwB (j : Nat) : Bool := dagCheckNodeF (m 668) (g 668) (hintBounds qwx (qwA j)) 91 (dagTraceF (m 668) (s 668) 8 qwy) qwz j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwC : ∀ j, 0 ≤ j → j < 91 → qwB j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwD : cert 668 :=
  lowerFull (kc qdw (kc qdx (kc qdy (kc qdF (kc qdH (kc qdO (kc qdS (kc qd0 (kc qd1 (kc qd4 (kc qqH (kc qd6 (kc qd8 (kc qd9 (kc qed (kc qnr (kc qjY (kc quC (kc qvy (kc qfL (kc qi1 (kb0)))))))))))))))))))))) (by decide +kernel) qwC

theorem qwE : cert 669 :=
  lowerAlias qbM (by decide +kernel) qwD
def qwF : List (Nat × List Nat × Nat × Nat) := [e 22, e 23, e 24, e 25, e 26, e 27, e 28, e 29, e 30, e 31, e 32, e 34, e 37, e 38, e 556, e 404, e 275, e 89, e 90, e 104, e 533, e 486]
def qwG : Nat → Nat × Nat := unpackForestF 0x2194324959894a2416a136a688e8294c000000000101593b458c961c0512456a1b473f15440546806e125a00000f81e2a11da05b00000805c0000000006851c000036541483d000fe103ca00f0903c8c0f0903d00001895a520f0f83d00001a04b1a050f83c86d3e1947245aa113c24da9c23a62929a14b66529a25a7a0f0424760922193724158fb4a2a92da12d7a0f4ab476804c415a864ecc84068d1c424b000000000589261056680b58a461a4b14a59249680000520ba383c 7 11
def qwH : Nat → Nat → Option Nat := hashLinksTagF (m 670) (s 670) 8 83 (unpackF 0x3efd407002ae2bf5a79053d0900f0f83c53160b060d31c26307d03b6398cd3f0df3de90008c628280f7 4) (dagTraceF (m 670) (s 670) 8 qwG)
def qwI (j : Nat) : Nat := unpackF 0xf852036548a915ffe115934873bd08000405a0065237180abc1331104489c082a7016afc00000 22 (unpackF 0x2637200a002242430000b00002022d3062502150135003360050ba202055ca86b30950020b0022060 4 j)
def qwJ (j : Nat) : Bool := dagCheckNodeF (m 670) (g 670) (hintBounds qwF (qwI j)) 83 (dagTraceF (m 670) (s 670) 8 qwG) qwH j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwK : ∀ j, 0 ≤ j → j < 83 → qwJ j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwL : cert 670 :=
  lowerFull (kc qdp (kc qdw (kc qdx (kc qdy (kc qdF (kc qdG (kc qdH (kc qdO (kc qdP (kc qdQ (kc qdR (kc qdT (kc qd2 (kc qd3 (kc qr7 (kc qnr (kc qkc (kc qeY (kc qeZ (kc qfp (kc qrm (kc qp1 (kb0))))))))))))))))))))))) (by decide +kernel) qwK

theorem qwM : cert 671 :=
  lowerAlias qbM (by decide +kernel) qwL
def qwN : List (Nat × List Nat × Nat × Nat) := [e 0, e 1, e 2, e 644, e 22, e 23, e 24, e 25, e 26, e 27, e 28, e 29, e 30, e 31, e 32, e 33, e 34, e 35, e 36, e 37, e 38, e 39, e 255, e 510, e 40, e 41, e 42, e 43, e 44, e 45, e 46, e 47, e 48, e 49, e 286, e 556, e 288, e 404, e 235, e 267, e 275, e 511, e 236, e 194, e 621, e 645, e 646, e 647, e 289, e 648, e 89, e 90, e 649, e 95, e 96, e 104, e 111, e 650, e 110, e 651, e 114, e 652, e 557, e 130, e 133, e 540, e 653, e 533, e 195, e 196, e 486, e 654, e 657, e 656, e 658, e 659, e 237, e 238, e 256, e 257, e 660, e 661, e 662, e 339, e 340, e 663, e 664, e 354, e 378, e 386, e 385, e 665, e 666, e 667, e 500, e 668, e 501, e 669, e 670, e 671, e 534, e 549]
def qwO : Nat → Nat × Nat := unpackForestF 0x1f212a00000000000891168b8a527c80e942b56000002a792e86454219052d9edb400000000002d3b76d249ea3b46587212e0635741b5a5e7b67812978a9047dae5815da604ec59d3b166490db8ecc550000021dc550000008be7812915cb036778d154c7d667d85060604ea22d573ec66a044e5b914b00000000000b99152ed1296e44ed9c844c78968a885cd1e97df234db048ecb0c5d92b15106d79000001923667c852448051d7893ae13748e451a0646a65f1740000000000117366a6e1d8ae67a2a51a99325a82e8ea9434b9f407ab4c5aa6e168a8a50bb0949ec354b5c16db923f67a1b20612a7d9168ed96bba656dd7b4f000002a74567c8d7d32a6ab2f5915623532a8e24b14ed86d5aacc6665814236266000001d1c5f86417a7695e02e96df2141000000b0c55812d4a1956a79ed372c95183895d400357b85a8000003429c72c950159591dca5b7c8d1c992604620daa93468408ef2512901e1988095c1001536695fb5c59a0a4660000020e15b45c1e9ed34784011adb25e7c41580000081959eeb24e7720d9f23450000003286c88a542d0958ac4d500b86ac9cd5766c6658cd74cb85ea5015edb56b993595f6357ba6d6b0d36595652766d6b00000000000b9915517a3628d1685423a4695911436229058288b47ba64a60ba5b90e542d706b4ec55b3fc5d5ec516b536c5b419a8185f3c8560673544280b227a53000002400342b91da06026a6f16b45a5456c9411b25baced170ea52d9e4a8edb4779c5693cb549b4d94ec86681815db9133000002b1b5d4ec9aa3485ed3e4e6d902b3b319dec8629f45ac4b8524ec4d95324a4909b800000bfc5b1e7b4b7d4158ed95b2c2d3cf1839818d9800000574d5b29b650944f2ac346a9cd9f4fa3578c5193b3473be59a57260a9c15b4056432a9ea029397c8198f895502e0daa6d6481c54218867bf09550a02ec2495aa83467aa9a1a384446e922e8b454e5591b536da9d15e22b6636e95c0000036e16a0d86c547159e925c0bed34c13766e4d1ef215b68d5961045dba6d2870a5872f15729c56ba9153658520be0ee940274704b1f246aa4b1553c160c3455a18a6682e96915c54120d9da782c2fc1196d0360000030435900000109c677c4d5c00000dc29a80bc5681899e0026d95691c000009da572db36619693cff15879ed160623568c0a56cb56a9c0b20635f81893ed90278400bb30b64b424e35b054802d9911846a50d3c4825fa9e558000005ab59089a525b519d7d81b0000020e1390000015d86c8e095e4a3566f6565f145769e0baa6a7aab490ada5640000029f06dc9d1b6b4b5675f19c4f26673115800000bac5398237a28c94b2d25688b5ab1c3673b652d7d95dc704aeeb1424ec5693b23ba68585174762c212ebd4574ed19dc5a607c4d975ac5e2140ba8996a010911c1355968d94a914303f590000009071991636d3fc96106456c2e1a8000008e515e0616a28c15a1702ca9c8eca2a5213ad9db52557c88fe0b85ba9c92c5414645d598f186b3bf59836a3547115109c55d1e57a0ba6a000000f8456c151921526002e19a0bb678fcd993b14aa500ecdb95bc56d9ac14556fb156e61464271740aa58d2ad58ed92b36e5ad241618ec9c09d0441525b97b0412c219a38237a26559f8d64b7e54d32a48000000ed93b5f691df226779ed1f3ed6b0be09c00000c9cdb4000004ec55eb4a657c9199f946495615436a5d0000fd3f065956506d904b0000022295eca715c0b06e3cc1d131a551585534ab663db59b0bb6655ad99273443591558217a056d5528b451745593b24a4740a6e9b66a9d16a5f355cfa54d12950886d7800000c4b1533617a65e51ad903ba9b194521402ee1e8683563b68fc0b262ba81597b36657516800000c1295a3845bba61287a95a987154e22543c616e822480000035682e22499125366000001d7c5d0000002fb4766e1521085d2e2979d18464ccd556cb765f659e3c951ce35900000095615f14b4178e9629e94c51c13cedb4b80759000000b5c9ab4f16ac3b15a494657c8d5df59501f515516b5d0000020793c5ded9d66a6d00000361a5aace0eeabb658671661025b54c9689d464c24d2800000000000b0b573f45c4b4c668181697db6665e59800000be099b72344911158213455de9a86f2365489082fa5746c9a8ed93389c5346db565d816400000cfa57ed703b000001dc856b5d176bc2603e79e18216a3051529403302ed9d9185a92d16b3816066e0f2dfa522d2549b7b54c7099e18b5ac48d55b3c76690979f212b0be0dddcb578e0d2ec13672c2d9d1b56b2c099a1026bb044ba0615b51218342a5545d19ae986782e928a295e88a57f5c4550f0525b934b7b31d800000c708fe18a5674692ab382b12f5a4db953c9c52f27347000000000004ecd9ecc862c151985095c4ec8e800000a50074000000000023d8466e491d1d06a3b6d5e0b8568180d5af955bbc5461895a5b29553b15300000000000b025a88e4557d5596a6d663261b2d414958cd147c04036f59e99266a9b1b5f21536be57c000000de939c9a6002c9861045533c119875640a51f53b3578425aa55a458184e4000004ec94e3834750e56a3f456066d9f3013945c1aa0656b6ed15749b751384ecb0a6a0000025282cbbc54afe13bb26d5400000bbc57848366818d593b03683854d68262a5010c0ba6b22edb2fc01a2fd15d09c570829420e56b5b405e3834f64f15ad4466906d580b856a5012edc044da09a2a7c564ec51a2356563849c9ea3884e152a702ec46584d6046ba65ad7b049980d521c85b2505a13b14bd2ed5a59c564ec11947e78be8495a3564a5095cdbd6b8d8d74dbc6aa7cd540ba530000000b06c0be15c36a452a4d9d97b472c2d1cdab7400000000000872d19ecb6ca0e15ad3e7ab6c17e3814b2c316cef9290000018e12b5b41ac00000a508df67b472c20eea237508452400000956544cf4574ec1580f159a5056e49455000001fdb445d806c9a2565f61275cb5a746d99d1c577c8d6d6836dd5d1750605a82e9ad52939dd2d1404c5d6e515e94247bc807a89c5aa8959ad8958dd2d757bc5674719ea287a6e450f09356000001bb0588385ae1db65bd6502ac046008d995d456b0492df235d81919e94133c7919d82b6645359518c660be0ac00000000002c9b657c3190ed9495b406eb317a33d175ad142cfa94dd70447bc5230496a2a411729c5adc85269412b36c526cfc5a6095999305a88a5734405002d1d9b915bcfb19c00000b5c92a1702e966159f203773055a0bc57d5a0b20b86736e99c733648f5156b0d6494b15adf95f8fc168f1a56622542ac151969159f223708e1345fb55c24d99470437c8114f19565b419e3d2681f095210166d3ed58c1456bcc9da2fa5e02f5ae381470000002f85ba50078dbc66446d1a0645f4ec56cf6a55450da9244764ec1997b35e2b81d80bc573fc1516685946cd5d28b552649423634d0c7159dcc561525b1b98367fe142b136ca4b1516d03b000000000008645488e146d9a94c0000065f19d28b5d000002d4049896dd80000073115156255a640a683c561751593b45ba9c96e5b064c3ed54dbb5f75e9a80000030e0f2a2a59b0d165a3c669ad1b000000b955a53b34fa26d9c0b853000000a914bd56d166e352cb2d990426aa2759d3b25a7c95ad1d266cb217af347602f59cdbc57c16118bba4894a0b800000a9e8eb1e24a36f15b4fc6686457a8995a7c8d2da1365bbc5423823fa9b5d9c083421498454a61d0696361c5a6b453b5d15a7a058015b478f35a260139608daaa6d6a85c8ecd225291b19367b557c8d9c0000087ed50b03454ec92f66955a64daa53252756550abd642149b6fb256000000db8562a4d9800000177591062687c80d9ec46c64ed9a0a46ab9a92b6a250a7cdb40b85a36ed5d8db563b61997706e0000025585f1a214020c5488a57765d6963855e38357136d5acce7802cdb4ae36d0000023813331e198000001205444805f4465457d86b02e06e52a5bacd1d8ea455179199b93572c315c000001ea4e2d9057becd68bbb767c891694357b5c11a4f8667c85aa9284645a1260a366c14122381435d89551d0215549182d26563cd519cc6681850aa8a702f652506b6418e97a6b26cd9e91e0b83b000001de5643061930434ab7f5af06b5479e99b1e4570280f5a3a48c70d76f83457461aa0e45a6ed152d704a97213ca946ba9a06655a5f63c4e0f2355000001f5b6475c1d20bc5a32e94dc8171000000ae03600000218b6a2be5240b2603f4d94304570bed1745c612df1d4dfc542d694966a552c319db912bc9c91e0635a56f145b526d93e0db0914aa06546d9346972505e713900000000000b6416e0625702c5ba21952a5007c0b67ad3f59ed2352b5c92c222550000027db45d4b15289b5765ed9dbd92b128d5c68139afc0f0b08438e4d993b1470a4929b513a0d29810f4540000031586a6c69700000046219b5016a3ac5419326a7229a2ef56a5b40dcd6b454ec96d7d84b000001f215241a9782434ddc807977c6700000000000a8a96177b57ba715e5595300859a27a5f95695e2d568a5c92a8ab4cd881590685db7316597b4f46cd9c8356481815a9b85682e56ad704736e4e542b4e85c92e0604f0000033ea520000013f94eba652ed9047a5115d1c12ebbed10b081b4ec90f08c56d43150b895e8d8d9e2795eb7cd922b860d87158a8148ca6d5f5d4566b49396534dc2519d7d82b2be11636345c1b1d93f843d3e0e5d185a19690ea6846b38d571186e12119e04347c9c4eec145db0d156899664ec508a9467000002a7b672b75b0edb67a6e0648095ed251d8bb86a4ed17ca904f71817a59a593b699e0e26700c1b25a86d00000361a5646d16b0d4576bed7d2a9407d8136fc1350611544805db70512644554ed59c8502c0000036823a97250dc84565d80e6e984692c0e74903903a5aa1024b1c09b23815788c55a9404716d152941436dc4f922854c3a55800000b5c96b1fd6400000301271c225697b01aa04d90000000a416a3d465b50d9d3d0368ca9993383c00000030b54d2a99b0935a000002fdb525dc585f213b000002a7c5ab235a34a86a594999f2257a8819a9403782e5583035703ad98ac3650821b168c6db6495c000008e04edb945b0be12e06143cfe11b3015b000002c11462ce0d289d6b64d159cba3acb254a103670000011695e74696b0b866d745ab5036683915a3916a970d961745541a5453b137bd05b9145661781a9d7b67d9f1b40b86b5ac19b203527c8d4ee93442d00d23915a74696c0b85b06852504b460ead548085102ed5c00000b339e4bac56810584bd159a9c568edb5d1209751727a0a4968db92b864d243036563856d6cc5658c996d7455a2715aa726ba6e966d7b6ab64d285445546c94ccf455aa894a8195365f1574956554d15e55a5d0000029414bba69584856a68e5224ac5612054e0645bc34d5e3193c4581b5823626e4d3d0a864c0cd212426c3b21180ac5541b5c40000081e4fa38457066d140000059013a52456c2515c000008184c60bc564fe13cdb85765e4d9da06600000000000cbe99ad70378f2d903045a81854dc536636c4eaef3668f35a57b029a264d80000045059b1c13b16e0d2c126aa8a92af42610000009d05c2fc15aef1535d80ac400555949384856b082152d723b83919aa683614a572e1455285154bd0554ec94a7d1297681a80000020217606457c70975cb84a36f1690445658c9140b1600624e65a86100000000000000002fe14912014e52a6bbbc97400000a9e96cad37436b151b3e7acbcd76d9347ac15997db6a5b258400000810d54a2a5eaa41b65595bbf08d4cf467a8c970f1819dd299aa687602f19f47a53c7e951f635fb66d115414946d15b3eb5fa6f1b4000000f25aa2913450cd144da56d041405e5660000020b85702c5880827051c5384f9490029220623d8f35e766c670000034ac5a3601851d12d0000024745500495b15b56a508fc000000ead151b26bb7e94cbe45486454606453000000efd648185ac000002f80b9060695fc592ad24ebd05b36794a9d31680000036e4eed704b4ec90a7596a0000027685172e92a72352cf4d9ded355ba719d6b5661385240000091f1d60646b77294eea45680f152104574ec54800000000001a30566e48ddf2b6c25ed96ce3470a5195e7b5d8384aae9b56a9c55afb03d9ba4e5f225faf09b030456000001b713cc9c566a2b76dd21a904156a50d1e3946729a5b2039590000000a4550b2119a624e00000037a42cb2579a1959b6c54dc625388a54b70c5612057ec1934a6e1eb1c13350cd948a1399b09497d82994a15800000502958cf366d7f1545e46ea6e9ea7685dcb2d386245488a975f205ec5695a0e46ab6cd9ed74570000031dd64d8c94a25c55a68dda381376e6d966001e02e9aa1002c6729224723a3601b460934c705a916161ccc4a9c74648f7195b53550000011d049c9c4aec0b6a2ef59a9b8367401b17b46a000000000004ec50df225d02a150b084682e12c0000006699b36476a5116df2133cb214a98159000000b4b5eb24566dfb5f05d15800000a5c962a7a6b02c9b9b50273b697638247a6f15a1704682e16909b6602f16af213977b5a1b925787f161afa537c817e9a26ecb29740bc5f0da954bbd7682e1adbd366864974bba6a5931b6d723a4ec9aceda37962542a284618ed4a9413b4ed15d3b56b2c20d8000005b35db2cd6ab5cd9cdb94b7831571ed706d959191c566ce98b1c149c56559ecb6e4a95960645a8e049d14856c245a9f145b 11 11
def qwP : Nat → Nat → Option Nat := hashLinksTagF (m 672) (s 672) 10 1769 (unpackF 0x300fe170e9830075ecc305b7d705d020bd2992e15720079831f9ac7d408d2535d000c8b5bddd03d17df6c872b0579449fdf980c645c0fd91c56802d51a5d44f31d03e09f36cd05995062f46ad60c75ef39c008f7c9b93ba6b7464ba177605f3da9ffb7ea7f31f0710f0ccf511e0cd06cfb04c2c0c1ff401c78b458442f1a0f80726d0b2fd49bfef2fae43a14191249717290203201dbcb037ae346f76f2dc679493f001c1010b305cbe1d092ec9b0c152226e652eadcafa7a2a209a50edd670f8d42294812f9a9ba0fa0d87cb4f791829088bfe67e107816a04fbd82050811782fdde0f1b47277173a7a49029ad4fe09382e40d5cdc80d343b55d0de90b08c00280f13080c9b3304fb5d93107c90e5a3d78500ddff6d08c20cd96d6a450190f72ca1baf79dd2aa3ca05e33cae3b114a5e63d7ffd0826926d400be65509000c3796c7b0600ddbbc318dca50012dd233e25d08bd063739a9605e8e04a5390e9bf8df2fcd49f2fd0ef918616da13f8013c4ad9d07406d3802100eca52bc103307a24a09c41830cecd6b783d9670c9234cb9135e60c1e53d08311f11c600c390d9529d18e1f437edb8c8056611c7f83e6d5eb7f34ab28802aabd7fa33059de13e4a6783f212d7607bef6d008010c70020c8fb780f4a40918d70842902b32e72237994579043c6b45b64319101937e8a9fd752b012de8d2d4d0c40ae1eb306055dc1097070e84d790bb0f2f999541380a9f8bd68567068f4b48367cedd430f0c717d57d0828a03ceae0491fe0f04b9fec4c533fe64f810f69100912421833a02bb4c682e9147a8025094808f0f79094917007d7b2891a8d8cab50ea0b88b0c020c68b4d8081e10da179721ebda3c01f3e8ab034b027cc4762003217102d80a8afcfc0a0e126c7fd96c5ea83380aa0dd39093385d029b0c19018fa27b23578010945e4005e9b265090e377ddc1926987ec6bdc957669cf084846e54c1e49fff174fd81a738404010a5b58723819313220d6506300fe9c4c000381095a81e046f3f5046d7a2e9eaa189f5820e712eb4232000044d00c61b6e050c642f87870d9f06fef2025310001dea25e3d08e40af0102ddfdc01901bd4bec09b96047a13ced08a151d200b9a782b23043f720417fe5c610d00049734d34208ca0dc0d6b3c7586a7a27058d5acccf2d66d680b808f5aa5000fadb704975d509a3e033f8ebfde8bb3ff330cb236e3f8ef0e4a94040a6ce415dbaf5852849 4) (dagTraceF (m 672) (s 672) 10 qwO)
def qwQ (j : Nat) : Nat := unpackF 0xffe66003264780000000000003e36100c8611ec000350084800f7c860f0c14780000d40000003ec700088611ec000350084800e78660544177f0000100202003fa280049411ec0003520848a8dd4660a881c7f00004402020037d40000aa40ac0003510848a1cf4860022147b00004402120032e408009051e48100700a48e0c50800020146720075542122db10000000040288011190888f7c300000201013100f5782123c304000000040244008720888ffc0060000c0000300654021229f18200008040fdc0111008c8a686c8200200003000ed68a121c20409810901160200052084d4a800000020001200003f82223a20000000000000001856080942800000000000000001502023a924400008000a50118710ac8f04cdc6082804530202d442120110000020a0006000037109c8b140000000000010006f342100d10000000000000000ad1090830750000020144000006402020dcc00000086511c000010096bf62f0c4082004780000de8292380b41a824c451f0000150084800230800020202000004402923c080008048451009011f608caa6200000020000020009c40821c880000000040008003f70848f7200000000000000024702021807c488108011e00003790848301d1200420306400009402120c058150088a11e00000000848501000402209440110277423a098400000080000040015a2808721000000001000100077c2121dc40000000000000012f40008101fe060020000000009902020c03c000008010c90011780b49500c0000020100020040d02d25402e098248011e5000b500808000a4460620147c0000d402122982c21000800101000158c888a008d02042024580000570e120c02141000800000c001fc08496008500002000214000dc0a160c0204a000c400e1000350004800080020420001925004c0ad754020000109401a0400150084800080000020100000045742d27c020000008040800014740848b0080000020000110005f4a120c02000000440080000010395a1008000000010000002454202148200000000000000007409581507102002010006000dc020004014000008041e140180008484005000002000584006de02c240014100210051300001380849700406008800c08000acc425205c10080009080090002710958100400208a0041c0104dd421209c1000000800001001040095950040000020100000001402024c01000000000000001830080970070000020100000001302d25c00f21020005160400b540b495002882002000003000ff02122c00b200008080880001f00e4ce0024c4002000f84000d6021208008340008a00e3000350084000020040820001a150092029354008000208a10e0800350084800020000020100000027d83925c00800000804080000ddc0e4860020000020000220007f82b238008000000a00800003500e6d40020000000100000049582021c8080000000000000015c0e0d4a01040046222014000168293520041801200415000025e08494001022044000580446148202438040000080001100095c0e4d60010000020000000001402425c004000000040000001580809f0019020020000000005702021c002008009090000001fc3958100080000208010401057021a20003210008000000009fc08680000404002820400000ff0393500010000084002100437c084a2000466000000000a0675c202800001a8200000603c01530848090004e0688005c030455c25681000100208000e70011000868000004000000031200040001abd0000b01000004030095b086d0a000260d64047e400254021200800080008000a9400040084a030003e4d0006fa0000000218dc00007a088a11e40003500848a000010a8028008000054421228000040808800e70011340848a00000f41300478c000d400100000003c704400600001530848a6000091430003a4000540212280000200080000428095f085f200000f802080180a0056c2176a400018208200290011100a4d40000040800000200021100435fc000101a0200860443510848300000400a8804c0300dcc272290000083184004400405029589000002042000114006510a561c4000081404008d100856084977000020065041c0c0056c2326880000400c000000000440858300000100008008140074c212ae00000200800000000102004c400000080028010010075021a1800000300000040800157c848e1000000c20001940009402160400000020000008400115094dff000000420145c00005402135180000010000004800056091bf500000020010100000ff021200000000040040200001fc08480000000008000180100f542520440000001000060040156084d48000000031003a5000158212ac00000000c40000000052185a50000000030002240005532322c000000008a00e58001910a68e00000000228000000044431b14000000008800850003d0cac8e0000000021900370061502562c800000008641701001500e4f46000000020945c0148d40a9a29800000008051600018502b495600000002010040006de020229800000008040c90040500a49d0000000020002d4016d40ab22800000000800081000378c080a0000000020001c0000f5c21229800000008000603c0150086a0900000002000120000d5c23378000000008000400001570848e100000002000190000f64232ac000000008000200003f308e8a8000000020000800005582222c00000000800009001944087830000000020000200040702c8dc000000008000050018d00a4f60000000020000100029d080adc0000000080000100137c08080000000002000004002ff0202000000000080000080185c0848f00000000200000300247031218800000008000004008700008520000000200000050084c2171400000000800000013a7b00a6f0000000020000000065502021c800000008000000019fc086bf000000002000000002cd025bfc0000000080000000017b1c485000000002000000000170256d400000000800000000001014871000000031004000009482120e000000004440c90001564958b00000000100018000495021284c00000003e00e0000153084809000000004000a000215c20a5f400000000a10850003d188482000000000210190000e403935000000000080044001393000af50000000030028000217831b910000000004006000005248f9b800000000100140002140616268000000004000140015208ccec00000000100000004150216fc800000000600c00003bf187a1000000000080180000446232a8400000000200200001110d4f41000000000800c0004c402180b0000000002000180011100d8b100000000080000002ed435b1d000000000051100011d42ac8a000000000010400002fd0a0008000000000040188011dc0a087600000000010031002050a821c8000000000400480115f280877000000000100020045642023dc00000000040008010100a49f6000000000100010029dc2021fc00000000040004018502948f7000000000100000040d02025c0000000000400000095408097700000000010000002bb42021c0000000000400000019e084a6000000000010000000038a021dc000000000400000000008727f00000000010000000000013edc00000000011000003fc08480000000000000600000ef021a01000000000000e004005c084b0100000000000180006040012c8000000000000600010570849a3000000000001205005402937800000000000048444054085ef0000000000001001101542162580000000000040050272084c02000000000001000064182137800000000000040001054001ff2000000000001000045fc2127dc0000000000040000152084af000000000000090500d40a560c00000000000024904150086b7000000000000080510d4021609c00000000000201403d60949600000000000008000ad742520900000000000020000980096f74000000000000800023142560c00000000000020000b4009c9f5000000000000800005fc21a04000000000000130001130181ff0000000000004000444020a8000000000000010000bdc086802000000000000400025f02122980000000000010000840086a040000000000007000200000a94c000000000000d000110000ff100000000000022102070ad21fc000000000000800184108c879000000000000200021500021c800000000000080007b4000812000000000000200007f001a9c0000000000000800007c000a61000000000000380001702c41d00000000000004500ae40a4977000000000000100065482121d0000000000000400181600c0fd00000000000010001990a025c80000000000004000390080034000000000000100005f021a010000000000000400005c0823f000000000000008000e0c21a1d400000000000010019540848a90000000000000400614001abc80000000000001000057080aff00000000000002004440393384000000000000080100c08087000000000000002000fd42022c00000000000000800103092a75000000000000010021406160e00000000000000400a4c08097000000000000001000578202d2000000000000004000430809ff0000000000000040246e0527dc000000000000014186240497f000000000000001005042528140000000000000040003084992000000000000001800042424dc00000000000000138160888f70000000000000002a06c222ee80000000000000001bdc0863f40000000000000000641025bbd00000000000000001858091bf600000000000000006090a1a080000000000000000181c095aa000000000000000006bb4a127c0000000000000000127e08c8ff0000000000000000495820abc000000000000000011bd084821000000000000000044480129c40000000000000001105095e510000000000000000440c213bc4000000000000000105c092bf000000000000000004060017b040000000000000001015000ca100000000000000004018219bdc000000000000000100308434100000000000000002d042120e00000000000000000bb008e820000000000000000029e021afe000000000000000009fc0848f700000000000000002604a4009000000000000000009350848780000000000000000245024bdc0000000000000000088200482f0000000000000000214024afc8000000000000000085a087c7c000000000000000021182165c000000000000000008470a09b20000000000000000219021f7e0000000000000000081f0b8075000000000000000020602c7fc80000000000000000806085a7f0000000000000000200c202470000000000000000080101281800000000000000000cd211319000000000000000003c50a4953000000000000000009d00825fc000000000000000025b084812000000000000000009042120c000000000000000002250948540000000000000000080c2405f400000000000000001fe0e48f0000000000000000005d4252150000000000000000015f00487500000000000000000478a8258000000000000000001170868140000000000000000044c012a440000000000000000111090cf7000000000000000004143539d400000000000000001060d09f70000000000000000040421f0e000000000000000001d20e0de60000000000000000021c2021c000000000000000000fdc908b7000000000000000001582065fc0000000000000000053086a6800000000000000000160a0258c00000000000000000470819f70000000000000000011ca425fc0000000000000000040090a330000000000000000008c2200c4000000000000000001c191a710000000000000000007c2427dc00000000000000000162b09530000000000000000005ca403e80000000000000000013005fff0000000000000000006c2225fc000000000000000000e080beb0000000000000000001c252fdc00000000000000000030069230000000000000000000404801c0000000000000000000000000 102 (unpackF 0xf10000000458d94800b9649494a00003c1b4373483cfcf40599c42d45439ce938001bc00da0a085fb113bbb4454244ae000000d95174116c84e663235c0a2912003692086000188a585780000aa449ec0c082ecc8bc0044b59b43a2b37c265b3b2f5985e004bcce3a003cc4a131d0f84c3b0025cde1b623f00151132c9ac269e00400004db262d29042cc002d4e288ce1b179d4c838002bc604c9a11e380017801c54b000016a006a299530000035d24d499dd46e62b3f400000584e22ad2fc5c268275acc1664a33f6780b281b47e022ea340000a117826e60019e58ab5d315b53c133801f1400006446f64cf6021a13001d4b11200000d1443f24221a3800a42e9284ce2d1179e5262196bf4804235000f26722370ce09658844c911319c8a4e9799e7c009c9244c009601a30132fa19a20b218b658002abb0ce6a058b0889828801fe8644150000b003d180000153c20001800028f5001967e992b4ce45032f4f6a4f0004cc00139445490003198c4e37000840013749b420c81a19c1656000157cb2a08844c00003ba30204150e0a49188028acc1c36d204ea802dce0057968002610ac800001e211662d0000132ee59421f2562d27a34b48e8d46cda49898263e4aa1000166f805401a58cfea94c0590400000b9f5332f9b0c19252043f502f65a4b1173c0052516198983ccc005380216214da341c00aa805f6510030e8310008861e0b3804c261346a785656214a000e5200e91a2600001fa1919148c8c354bce3aaf000001600132d97a000d0002a00000d0006f000700094292248b040a8b0054188000ce02002ec8b1f7e000c80089018cc1300800006d010000000311be85056d3f0f00000269540b818fcfa006d0c81eef3584c00659b4c8005d1f802065e00401166b1d2ce79256b884002631460003a1f93c420f3f15259155b1e9aa670e3d96e8e590c4b6d829444ce6f054485e002f0f61297004e57ec100001d8042a002140095800006779000da929e0495a610c43000004c3f914b32532152003d09826b463800009357a55422152d394e20498026f171e9b8a48f18408a0a905c84012088224000017d1292e27e99e1cce009bd04ee8c99d8ab5003405ea8a98002533a0524002600548ad116d800820a004908d16a7000013376c14e87e2643c004aa1898085f3c00000009992e224b19bea532c000010e0085a08aea9720002c90a683a7019001bdb40b25001d6c733950002c02000a8006253e6aaf020000021602aa023f0038c18b13384c245d33d20a1320a84d1a0b2a800000001529161565800ac26000001a2d134c0000081825866fa13b91a002ac111335004b90c087084d1a5669230d8150002c000c488e0b30799ab10e3f002edaa13059d612c200196aaa009d061a7088089bc0007319180b9d999f63136cc4280013002663300002306d9b8008226003487e002ab944c8d89c7a480002c1cc80047054aaaf00800052339c3800672a3f682ab354a8d5411096900c5448da38007c0864ed464b26360057ad40f1162a502e00000bd88830389858944b82ccecea0800a21d668480001003f4264f004981000593728066000f4020034d198a6d5d83c00af004412c000045c00494b8a800fb4380274c7130fca6690a86d1eef630002a5c312f28f5147800b000058e1bcf856444026f2a984a41096bc04c261d1780013595041e1a7a13ca8b41889d364171a3cce1f3392c00da005084c2a2f884001200180f6c902bb92a266d99cbe0ba23c97c41011a002346a229ac0000000a33b57802aa9d3f98d6533001b44c333eb6832e0484a5d523109a1668a00084000005806660a059f066296519c00553b800bc04000025e0260a419b2c26800ac000b04004451084e8a890f23e90003108401180006d7b3394098325798800551115a5842562e001e910004f06e520711c748969a991a671a83cfee867a2d66ae7d01000713350c44456c02e0d330dc45ba211315800562aa7e2431390e84c9600001026e00094500233af44cda37c3426cd36d401b3909cb078004a45800991080112001d2fda00010a40001300288002647a44008d00000de910254a5c02378144c7c2e801eee42a948aa89002b8022915095667b0004e10001582cb2c91334c06a403d2cce154014d1c5f8f04c005a65a3854000014a7c00438855272434b5c2e56d2f04cdc002bc008b52a84bc00202ddfa6f000a124400107c014d52374b93b9d81c761e3d45dfd11000722c670100026f92400042193a802228a2b3f15c0000000041aa10321e21130bcce00398008c2a2b3d4d893000990f101fabc4cff2b2885c23001b0001c9305400000997d60239a2e44cae2f958000000251289c3a000c01913140512d4912912007815822671d09c001537d053e8b879d8260010899260000000340005a3c00b4578e83c170618c5afd00000a4000019c422193800420c33a584d06004aca2000e884260003a3472008f2ca320000154491039855788b0d8003268950981d367b80000936180032830ab446c9b9907d22a2099b0001e742f8003ca98c97c67000c4a00000099668f1398cdc3a9d0000911114d220b0430004cda8914a84136d04ceaf1002c0a13500159fb3d07308ac67904285a6f09800887f000e22c2c00001b2f100a244c00000024a5b0c28c16002013651292b29400000e0991800999a95e3f3ac5ca486488fa34230035c0130338c0ad072e098c8084c89d7c85679d4bc0205d32970c4d0001e9f0c954422f8880018132f006074a65241709d 9 j)
def qwR (j : Nat) : Bool := dagCheckNodeF (m 672) (g 672) (hintBounds qwN (qwQ j)) 1769 (dagTraceF (m 672) (s 672) 10 qwO) qwP j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwS : ∀ j, 0 ≤ j → j < 1769 → qwR j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qwT : cert 672 :=
  lowerFull (kc qcX (kc qcY (kc qcZ (kc qvn (kc qdp (kc qdw (kc qdx (kc qdy (kc qdF (kc qdG (kc qdH (kc qdO (kc qdP (kc qdQ (kc qdR (kc qdS (kc qdT (kc qd0 (kc qd1 (kc qd2 (kc qd3 (kc qd4 (kc qju (kc qqH (kc qd5 (kc qd6 (kc qd7 (kc qd8 (kc qd9 (kc qea (kc qeb (kc qec (kc qed (kc qee (kc qkF (kc qr7 (kc qkH (kc qnr (kc qiS (kc qjY (kc qkc (kc qqI (kc qiT (kc qhV (kc quC (kc qvo (kc qvp (kc qvq (kc qkO (kc qvr (kc qeY (kc qeZ (kc qvy (kc qfa (kc qfb (kc qfp (kc qfI (kc qvz (kc qfH (kc qvA (kc qfL (kc qvB (kc qse (kc qgd (kc qgm (kc qrF (kc qvC (kc qrm (kc qh2 (kc qh3 (kc qp1 (kc qvJ (kc qvS (kc qvR (kc qvZ (kc qv0 (kc qi0 (kc qi1 (kc qjB (kc qjC (kc qv7 (kc qwe (kc qwf (kc qlU (kc qlV (kc qwg (kc qwh (kc qmf (kc qmJ (kc qmX (kc qmW (kc qwo (kc qwv (kc qww (kc qqr (kc qwD (kc qqs (kc qwE (kc qwL (kc qwM (kc qrt (kc qr0 (kb0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qwS

theorem qwU : cert 673 :=
  lowerAlias qaj (by decide +kernel) qwT
theorem qwV : cert 674 :=
  lowerAlias qbQ (by decide +kernel) qwT
theorem qwW : cert 675 :=
  lowerAlias qcN (by decide +kernel) qd0
theorem qwX : cert 676 :=
  lowerAlias qaj (by decide +kernel) qkF
theorem qwY : cert 677 :=
  lowerAlias qaj (by decide +kernel) qhM
theorem qwZ : cert 678 :=
  lowerAlias qak (by decide +kernel) qkk
theorem qw0 : cert 679 :=
  lowerAlias qac (by decide +kernel) qfH
theorem qw1 : cert 680 :=
  lowerAlias qcQ (by decide +kernel) qvR
theorem qw2 : cert 681 :=
  lowerAlias qaj (by decide +kernel) qj5
theorem qw3 : cert 682 :=
  lowerAlias qcN (by decide +kernel) qj5
def qw4 : List (Nat × List Nat × Nat × Nat) := [e 606, e 22, e 570, e 191, e 404, e 89]
def qw5 : Nat → Nat × Nat := unpackForestF 0x262488cd56a146c816c7860749617b44000fd902c580b2685cc809c0000c80dc0000420b0405a481425354c04c32256d4171a944100b12a566e0b01934c0482f130c8d6c4256089587960089680000b2532093cc896a4234000012856af178402e64191e060000016034c8d5de160c815c4056acd132023d00b2a12e48912ba49c80af225b0e521b84c4a1696064c80edc94400000425a100b45b541e1b32122ae178205a6c0b32033a8528235648d702a44a00b0000008d6a995c8c488402574561a23c00001703c300f2b852bc5032257100fab95200001e06c4cd53215ac807420564a968f95cc84caa12d865200000 7 11
def qw6 : Nat → Nat → Option Nat := hashLinksTagF (m 683) (s 683) 7 107 (unpackF 0x7b70a55117bf05065a4319f5a5f49211a70670e06e54b0c51f4c10f1b3e26c647001512f1b9d753c0ed1be40e7ef39e01a6fe559380 4) (dagTraceF (m 683) (s 683) 7 qw5)
def qw7 (j : Nat) : Nat := unpackF 0x80060000cc00004801804100000230004004000000c000000000034000000080000018004001000000084f00000004000000003200000000000000000001000000002002240000002bcc0000c80000 6 j
def qw8 (j : Nat) : Bool := dagCheckNodeF (m 683) (g 683) (hintBounds qw4 (qw7 j)) 107 (dagTraceF (m 683) (s 683) 7 qw5) qw6 j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qw9 : ∀ j, 0 ≤ j → j < 107 → qw8 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxa : cert 683 :=
  lowerFull (kc qub (kc qdp (kc qsJ (kc qhM (kc qnr (kc qeY (kb0))))))) (by decide +kernel) qw9

theorem qxb : cert 684 :=
  lowerAlias qcN (by decide +kernel) qxa
theorem qxc : cert 685 :=
  lowerAlias qaj (by decide +kernel) qmp
theorem qxd : cert 686 :=
  lowerAlias qaL (by decide +kernel) qmp
def qxe : List (Nat × List Nat × Nat × Nat) := [e 24, e 42, e 44, e 46, e 276, e 90]
def qxf : Nat → Nat × Nat := unpackForestF 0x202f80ae02710b212614d8000949183e9d2003f 4 10
def qxg : Nat → Nat → Option Nat := hashLinksTagF (m 687) (s 687) 7 11 (unpackF 0xf6879606a8e 4) (dagTraceF (m 687) (s 687) 7 qxf)
def qxh (j : Nat) : Nat := unpackF 0x130087de78020202f 6 j
def qxi (j : Nat) : Bool := dagCheckNodeF (m 687) (g 687) (hintBounds qxe (qxh j)) 11 (dagTraceF (m 687) (s 687) 7 qxf) qxg j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxj : ∀ j, 0 ≤ j → j < 11 → qxi j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxk : cert 687 :=
  lowerFull (kc qdx (kc qd7 (kc qd9 (kc qeb (kc qkd (kc qeZ (kb0))))))) (by decide +kernel) qxj

theorem qxl : cert 688 :=
  lowerAlias qbM (by decide +kernel) qxk
def qxm : List (Nat × List Nat × Nat × Nat) := [e 439, e 22, e 50, e 191, e 404, e 89, e 91, e 97]
def qxn : Nat → Nat × Nat := unpackForestF 0x8d08c38545e0321114a00000a497089a1b0043740a91a0d89ca41402c318acfa931811f000006047ab693108ab0f15a2b4982493059aaa5b455c08cc0076389c47038422b5289304da5a91513b05800001282b12b5c508bac0078d412a90516b290c093cc4ad3e24c7f4a87a19065a200000460582d155ac24c0c540007e62559422ab5034600962c119aca48ba4433288884d000002e02d000009ed5181a38000060296b9175401b2e35d5c06d1a0b180159535c506aab8d55282d0f45613686265198095b5064620586a0b400000f05a8d068381451832000003d058c6d7128ad2e02c694a826d3cd8163013b22696da0b0000030b4c524bc6ad16362a800000809244d3dc1aa2e455014b85e152192a4793a160686a915801da5a456048e1091020a4c082c8d6aa6ad3580a1c435c00000f615140232835d456b8bcd70f41a041481e0ad1e4d9111a3323c6069e2c0d8d526800001368e08140000011347 8 11
def qxo : Nat → Nat → Option Nat := hashLinksTagF (m 689) (s 689) 8 148 (unpackF 0xa01d023426f2cc60801fe8448a5ce01670240282282c77706da5f4d99f9d56070670ffa7ea201e16bb0d6e0a7ac0c4c933f30e04c0c087849784e50707d2b27e0890f9e7ecd5ceb0c403 4) (dagTraceF (m 689) (s 689) 8 qxn)
def qxp (j : Nat) : Nat := unpackF 0x1200200c786e7000000000100e600e60010070200040000a60000a00000000000000002a60000c3e780000000000000040002e0004200a7000000000000030000c700e70201020083ef02222280078606ef0000040080a3210000000201a3000400ef00000000050004000002000200004600a320ef00e78700020402e70000264102044000c300020002e700020002000004 8 j
def qxq (j : Nat) : Bool := dagCheckNodeF (m 689) (g 689) (hintBounds qxm (qxp j)) 148 (dagTraceF (m 689) (s 689) 8 qxn) qxo j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxr : ∀ j, 0 ≤ j → j < 148 → qxq j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxs : cert 689 :=
  lowerFull (kc qoA (kc qdp (kc qef (kc qhM (kc qnr (kc qeY (kc qe0 (kc qfc (kb0))))))))) (by decide +kernel) qxr

def qxt : List (Nat × List Nat × Nat × Nat) := [e 439, e 22, e 40, e 43, e 44, e 45, e 46, e 48, e 49, e 56, e 89, e 679, e 124, e 208]
def qxu : Nat → Nat × Nat := unpackForestF 0x52e52d423d5403f000 3 9
def qxv : Nat → Nat → Option Nat := hashLinksTagF (m 690) (s 690) 8 6 (unpackF 0xa06730 4) (dagTraceF (m 690) (s 690) 8 qxu)
def qxw (j : Nat) : Nat := unpackF 0x6809603fc00aff40000 14 j
def qxx (j : Nat) : Bool := dagCheckNodeF (m 690) (g 690) (hintBounds qxt (qxw j)) 6 (dagTraceF (m 690) (s 690) 8 qxu) qxv j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxy : ∀ j, 0 ≤ j → j < 6 → qxx j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxz : cert 690 :=
  lowerFull (kc qoA (kc qdp (kc qd5 (kc qd8 (kc qd9 (kc qea (kc qeb (kc qed (kc qee (kc qel (kc qeY (kc qw0 (kc qf1 (kc qil (kb0))))))))))))))) (by decide +kernel) qxy

theorem qxA : cert 691 :=
  lowerAlias qaj (by decide +kernel) qvy
def qxB : List (Nat × List Nat × Nat × Nat) := [e 22, e 40, e 45, e 46, e 49, e 50, e 52, e 123, e 60, e 390, e 61, e 445, e 89, e 691, e 124, e 197]
def qxC : Nat → Nat × Nat := unpackForestF 0x5956592e5c575934000000004347003f5c5b7b4b895459357b47592d434f5a3589347a3b 5 11
def qxD : Nat → Nat → Option Nat := hashLinksTagF (m 692) (s 692) 8 18 (unpackF 0x98c30034b415e4e5b4 4) (dagTraceF (m 692) (s 692) 8 qxC)
def qxE (j : Nat) : Nat := unpackF 0xf4181c1f0ffe07df0000 16 (unpackF 0x1b30050964905b 3 j)
def qxF (j : Nat) : Bool := dagCheckNodeF (m 692) (g 692) (hintBounds qxB (qxE j)) 18 (dagTraceF (m 692) (s 692) 8 qxC) qxD j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxG : ∀ j, 0 ≤ j → j < 18 → qxF j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxH : cert 692 :=
  lowerFull (kc qdp (kc qd5 (kc qea (kc qeb (kc qee (kc qef (kc qeh (kc qfU (kc qep (kc qm1 (kc qeq (kc qoM (kc qeY (kc qxA (kc qf1 (kc qh4 (kb0))))))))))))))))) (by decide +kernel) qxG

def qxI : List (Nat × List Nat × Nat × Nat) := [e 22, e 40, e 50, e 51, e 52, e 53, e 54, e 55, e 56, e 123, e 57, e 58, e 59, e 60, e 61, e 445, e 89, e 92, e 105, e 131, e 489, e 281]
def qxJ : Nat → Nat × Nat := unpackForestF 0x3f885c11b231b895708dd0558c36441e0000549dd3344560001055221b4657 5 10
def qxK : Nat → Nat → Option Nat := hashLinksTagF (m 693) (s 693) 8 17 (unpackF 0xa986a248709840a8e 4) (dagTraceF (m 693) (s 693) 8 qxJ)
def qxL (j : Nat) : Nat := unpackF 0xed4c4ef796d85e4153d1410b77fc00000 22 (unpackF 0x466265b11a129 3 j)
def qxM (j : Nat) : Bool := dagCheckNodeF (m 693) (g 693) (hintBounds qxI (qxL j)) 17 (dagTraceF (m 693) (s 693) 8 qxJ) qxK j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxN : ∀ j, 0 ≤ j → j < 17 → qxM j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxO : cert 693 :=
  lowerFull (kc qdp (kc qd5 (kc qef (kc qeg (kc qeh (kc qei (kc qej (kc qek (kc qel (kc qfU (kc qem (kc qen (kc qeo (kc qep (kc qeq (kc qoM (kc qeY (kc qe1 (kc qfq (kc qge (kc qp4 (kc qku (kb0))))))))))))))))))))))) (by decide +kernel) qxN

theorem qxP : cert 694 :=
  lowerAlias qaj (by decide +kernel) qwL
def qxQ : List (Nat × List Nat × Nat × Nat) := [e 40, e 50, e 51, e 52, e 53, e 54, e 55, e 56, e 57, e 58, e 59, e 60, e 390, e 207, e 484, e 61, e 655, e 570, e 440, e 445, e 91, e 92, e 105, e 487, e 489]
def qxR : Nat → Nat × Nat := unpackForestF 0x111566ed28396c04d59b14e15168396e000012a4600000514e820d5b2476c558514c000fdb0150c915c95e14d580000548d608345e4adc12f6ad2db9566cd2c535a44551ab476c11c11341495800006c4b9493448570615c08579cb5d44958000040511513472d14b15c05159424b7049d314c0857052664c579224400001bb461515933456c8dc225d64571b2577257000006cd1c595c6c8fd315c 7 11
def qxS : Nat → Nat → Option Nat := hashLinksTagF (m 695) (s 695) 8 69 (unpackF 0xfcc368c0d07d733c4c2209cfd3c0b30228073cb0fa08c83410c808c0fc2c69ca0f0e9 4) (dagTraceF (m 695) (s 695) 8 qxR)
def qxT (j : Nat) : Nat := unpackF 0xf8424048a160a110b2e9194d44246778c80abc63046e2087ff08467782b0c4813044e0602a702947a004003001157e000000 25 (unpackF 0xd0d2c210009b179f80440430540406a7540e00090d004400097a5400414944810a057 4 j)
def qxU (j : Nat) : Bool := dagCheckNodeF (m 695) (g 695) (hintBounds qxQ (qxT j)) 69 (dagTraceF (m 695) (s 695) 8 qxR) qxS j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxV : ∀ j, 0 ≤ j → j < 69 → qxU j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qxW : cert 695 :=
  lowerFull (kc qd5 (kc qef (kc qeg (kc qeh (kc qei (kc qej (kc qek (kc qel (kc qem (kc qen (kc qeo (kc qep (kc qm1 (kc qie (kc qpT (kc qeq (kc qvK (kc qsJ (kc qoB (kc qoM (kc qe0 (kc qe1 (kc qfq (kc qp2 (kc qp4 (kb0)))))))))))))))))))))))))) (by decide +kernel) qxV

def qxX : List (Nat × List Nat × Nat × Nat) := [e 439, e 606, e 3, e 431, e 6, e 22, e 40, e 42, e 43, e 44, e 45, e 46, e 47, e 48, e 49, e 50, e 51, e 52, e 53, e 54, e 55, e 56, e 123, e 57, e 58, e 59, e 60, e 390, e 207, e 416, e 484, e 675, e 61, e 570, e 676, e 191, e 404, e 236, e 677, e 440, e 445, e 441, e 424, e 678, e 523, e 433, e 434, e 539, e 405, e 406, e 571, e 89, e 91, e 92, e 97, e 105, e 679, e 574, e 124, e 131, e 134, e 487, e 197, e 489, e 680, e 659, e 208, e 259, e 681, e 682, e 272, e 281, e 684, e 683, e 341, e 685, e 363, e 572, e 368, e 686, e 688, e 379, e 398, e 407, e 689, e 575, e 435, e 690, e 442, e 692, e 666, e 490, e 693, e 694, e 695, e 541]
def qxY : Nat → Nat × Nat := unpackForestF 0x81653ca012dadc5d1f6b545d6d5193c5a3b61bc5f258000000ed96e46c188a014f7611d925019adad55da366000000a023b5b65b05216e46e158fea4a8811b4b7d6800000216c6a8168dc89843538d1571d6979817c0000049e199d9846a58541824570e04d87a93caaa94d22a4f00000000000208d3c0000033359ea012e5385751aa657ea4fc2fb540000028a93769cd69ae03f2088dc0c176000000be2561f291ac9937a1d1592284b342950a03476e4518000005d8d740000047099922b5b7ea49d6fc6d77b168ec05e7b69103504356451a4d35439117da546653a554ed1541b0d1ced96c5385a98dd6488ad7ec305b2b716c7b2654645b69e466af159dd54665be59d69468ac2591ca5686e20d879c7d20851e12c6526c97c0c35657a5b0000009635f1d556646e1691b847000000b0b4081695ec003f4cd5d91bb5f722d548c347aaa17c00000614d9828b5c3ae948bec570000004d8475d0509f893c3ae178fea58152112b6b458709912293f2804debc56b1df1b5ba2540000000000053919e37b4d17e9702bb64b00d4c000006f39e2ba047000000d636d08e130b795d14255291b540000017ba5622612d10c579aa514000004649b400000768d582fe7a25210cbec677ead4d4e34da9cd60e445a4cd9d95b67a2808dd4e1672281100000087e919aa35605e4d26c17c57a9409d25c3f11988214f0285100000087e5189b05349ed9d4e06b54215939a521125522e044838d540000088d5c1ad86c2a79e03116413011ac034b470571c892c61e4f05216c46d5e80000019e5b921e782315aa5c14ca825661fc574de97826c57000002abd67000001d50667a4915279571981511ba574e616d27d6b000001133459680f09b25799a4f06b47d2f04ba14947000000ff0711d4d29da134000000000004840ba6c83e00000205d671749163796aa80d1527c6748cd1d83b54116d2c000000b6d1c7e12ca4f19827b45a80d1ce435719edb07cc57026d69a745a0000014e06684c0fc0000044255a5cc5446e55cbe96a6e017ea7a3549e51c0ea4e9b21d91b4764cc5b6453455081522c86d000001331650000007d4700cb9e14e23789a9712335513015aa0265000002b2b453769592294788a97df8b658035a2a33545745988c34d0000007c8660000009b153ada512aba4fab4d588616caaa574000000305580000072c16d2125d54e8ea653579bad562a85449516e23842000000000001395aa39b451489b274264336d62c9b4726c57d9426432e1ba9216c000000c12353b6d1d2283b03a4dd1b9560000023bc60026d98a012f26d199fab5b2091b5e946678f1a25f96c9b2db44305c9ced148224fa9c560000002f81580000019e1b0be457280d3e37b45ae851a8246400000222856321580000009d05308224b7d2972c30531ac1f14e06a26d1a86756a3dc9a8fc05b61e5b18245b6c49583ca5c000001588441f45f144b541ec5629fb5c7bc9a95514e0000026cc7a4d65b1a3b6ca4f1aaab846a1f15a91b64aaf1ac09d6baaed5c0bc5838a9188c35d49519cc69560000017ab5532f9e400000000001b756b4715a8d9b4b6575a8a9e792971f12295667ed1c000000000012295b0000022c962000002938662e24d467b6e7a559aa012d1d4d1d57356ac6d00bb05294e0ce1082e972d5000000000000000003dc53638d605e854aad2568eed500000000719a70136b00d751936d0ec5908626c48ad3eba46d2ec97841c6802759dc2a6a2809555bb452bcdb4d93569d053698345886d353785e5741aa37a491348c0ec5698ded75250156dd59e872657b4d024816618d5a0f725aadb199a505b5645580000048a8fe2285a5c20f29396649f15e3a34da7851187c55000001b882e46e13d4e8195989916d0660c4d7457d6cb00d6dfaa3ba50158000004d497000000442d5ab2354aa916aa7b563e1154000003b65b676d6a7691589b15d53a5da5014c38ad282796a9940ee6ce7a7ea95d6c26c8f79e2b34663b71b687b568165988216d0000011c15d798d1c51b6606d16867b620064d6b1b6a48a55e05b571a89703514f5885057bc57000002c1a645bf19c0000049e57c6204228005dfa853470d1537b4949ed2927b571ec5651347c1bc4a8bed6772cd789b36693ed1621b479b4d5a3184488a0f8000009b5168d296e52412e22b5749d16293d668c65129445b584d15942541a35a00000001651a4f92e762d51c68468361116d34648a4dd27c5f0e2d5958c6669cd5848a3553b5d89b25b2e216c7a04f2fa59aab84f000000000000b20fdfa9493fa529a556b332da969364b00d1eadb5d9c8d5aadb450265587c9664a49b0d0144152911db15caae95ca9962396511e615f4cd1e8be95609297127d677ea4bc821370d490e0596a96f9e85d14554315c00000395160000005b519d6135d3ae978e445388b15c00000a701c2c035f0000022667a60158216d6b7db1620a127006d994e16b4cd9ea41468ada5147cb46026568c8a5e00000027966000002c034d46e568c885e2f75814cb6277ad5aa0a376875989b96446ed3cb14579aa4f5fab57274570ad83eabb5c2a015d994d5846b564ccdd80000000000237b473dd1a8000003911582f97a2a09349b56b9940ddea24d03a555c25610000009b4675389adb805b00000127a662bc0fa05c6b02606614a4749e16a37a6b2b6d5d3d34528c5700000000000142055a4e1b9b286c48ad5c000000000027723528091c00000a215a1c8b4549e59c8715e3b6db4000007ea8dd10b6487e558d945a026daac9a4e1e812d4e2472555a5bf46d49e15800000000000c115969cd5ce4a64a589154e56a48a96d1b94f46ad154bc66390d6a322359dc8d0ad236ab2590000000000012796657adb4e19541d495c000002e296ca001b2b4d1daea6c0000009b25348a11c8c367a5a9b009c572308e801b5634b5da8ce7a87ed59d3b551d4d1800000abb1f1a494c14614aaad680000014e1474c89720595766a4d8f735aaf097e4227646f17ca0b6c8da9b00bc685c515657e78aab5a54ec7a9971b25cc6c1f2d589484b0000001b35657e9144e4669e8590f735600000000000208d54e43565bed9dcb0536449b2bc257026d5ac345e0d413e24a5426c17c0596646ed1ebc15f888591b9457864d16b92452b515e1f4593dc95a0505b7ea8fd008747885900000051a13c9224349459845b455b515d7e044b06d912282f24a5500000052410c0000048a92c0000053b9e96846daae5980003f041144ddc57af014801d672fa9696256e082d551317c709580d2e7a28f1b44c45f48a91d22823538d1ca01473a2192a084b48b15c000009bad14000004945a87995d24813e3293c1f75a0c156e3fc9c466b5c53899c000005b01b2a7935a80d35f893e46e91dc80666a8d9805b664b61111906d44d5c0000004e617c00000376d197bb465d11a80000002717e5796c4de149a30440000000000046ed5e8a9550bc592abb4f00000079d710000002fc6039115d3d35da8211c920430000023834526d59dfa92b000002a156076018aaa45609ed5622a57000000eda5900000045b4d7f6d52a013746e17e3245a48a8dc0000069cd9c0000093d5a4be34628e92a2357c000000c112b372110fc56b16519aac9561df1740000004a9800000054e8d922a579924d58db5c842d16c034500000012c582b19e258d70000001620430000000c67a116d1c8c236366d1eb91268de5996615d46e1191ba5f54ed1e6d2643e11954e945ab29795815ea429508223b53892d0267896e9d92796a9089711ba4f2b717dfab5f58813caf26d000002aba6669c5a8000003f017c000001bc9357a053494d986786d8164de5fa6c99491d7e24481619aabc57a1e0d4f7266000001d857a28093cc123d0000010d3455b4999a7166470d34018355be8e8adc57494da800000992554000008a358221b4544cdf56e056000001d826c0000002db4b0000000000022096c00000b12d14b1166000000ebb425385995d06673614c00000a421512281749e1a9dec56a5115c28a627eb178eb852162d59bf34700000217e7838c5712283f484198822477619e8cc46d5755a87cc670a2981d826e00000222c5fa48d5051c6a000001b315e26c945ed0520ae991d246c26c16d6214368e0652285b376990000004cc99400000516d140ea5500000159457066d940b9580c4931d85769949340000052e14c0c376a781102f25c1971a8099669acd164257a000001b825288d5c53325948a569d1a469b35e8000009f2d14000007e2d1c07818996d5243c5748ad1e05b670ced88d912e5b4598df4551489b93347692115e23d6e56d16294046af11aa652457a45142c833a831549b25d174d169856853ad90e38540b6d5419b6d55a10d7324e000002044668df5980000049e95a6226c72119921a6c46f16e53a462291989b36a2e2d5927b47a1cd58000007e2d5c5703c85a16c000008df5a9e42644a75a6abc6748a15c0000001715c8c35518d5e1f3356a1d16abc366acc5a80eb4781699eab83e09f1983b35d7ea17c01a354b8910823474b85704d84faaf16d1b8574181b293d6a80914005c673dc530cbe7866115400000a335d82f35d87e958000004ded0400000648950dfd7d54e51a4293c80d1b400000842d351c35d87ed9000000aaed9d25146a2ad1ec717ca8497297154856d711bc5788ad1d5eb452b6d7cbe946545198000004d7180000005bed1ec4b5539a9128f6783f117a05b5a00000259c557ea4ec000007109280000048b16da7567538d9ea7368966951c215d85a17d93b56aae11d27b461f2998e445b4e614dac15c00000000000000000adb4f6b80cd0ea6c7ae910000007e315c8c345af055d3326d6a8998d2c7a3aed390626c88a91d6615c2c20b07525646e12800000442d1851678ae21b251b6c816d59612643048dda6a5404a9891b94e5a09b4ad85611859127b5f5be8da3293e6e014e10b479055a0e435f8991d9bca6c70b19a703454121109115c0000027cb5d87ed18adb470000000000003a51c000000000012546b3e2d51a746a3045060bb5a256d6937a529ee5b00000026d5a8f745a19e58925457aa8d5ac035799249e1a944b2651e0404426cd9d4e137a2a51eaba4779257aab8661ac9f0791446e4558a024b0000010236c55a13db696c53b5e91c3476961b12294f000002aba6a694da9f2066000002abb4725213c7a043aaa57c4c4570000000000046d9ea0326c19e1b8ac16c0bf1e9a505f8e0d7431c58198952c305f6fc9645216444251a7e568a7c950b795cac8d90c695a1df15605a4f1651a8000000921700aa4e50b1a135e78ac71a82c83b000000f735722094c8a0459929142c3451e6d91a726b40ad98a012e00000067466ac25591c26a5388edfa937000002c9955a035a122a3b73694e4535d000002bc25b91a5057a05f00b9e14e25100000104a447684d5fa85780d1549b15700000122b4b1bc8d5d1825 11 11
def qxZ : Nat → Nat → Option Nat := hashLinksTagF (m 696) (s 696) 10 1428 (unpackF 0xbc7aa272068774320039d55b0e6fc9409d1b73e400a0cb2c82065f3e0aea22b8e060fedaa0896aa686bdfc8a39f6dabacb302622403aa10bd8f0b5605cb00640749ee8663e00895bb0da0c0a950d423030458eec0259de30cb654a016087b4b06ef080ff96e968b0e77e2f9302074560620461378d090e003301243a2eb0ec6db58f6f00b0d2eb474df261160d0483dd440544fcd13c040408dc50e0c11961cb008e4a3edb470c54a30ea5d86b106ff6c0f06625220040fab5ba45e373490cd49da709649b3466dc065806e0044e12e690060a06ac4073ae2d3000be27b0c60c10f1c0a8dc23fbbdf79b33daa463d7b0ab3506c20fd0c5f7877030a43a401aa917cae077e1ae440619bbd5cb31d401f0f34e4ec4cc48aea1ced0b86ca3a79a3059bf05de6a5f258629000cbe5ceb96591334c67ec5f7404daab0f0e659703f07045687e9e4210900ed230442053e845e98800f80b8b04dfe03bc07b4a1264fb00a2d5006a03271609ec67661590001562b783030c6e000a740eb1d09d82265ce2a305ce90583f9114fdd453bbed20019d00066d04ace76489d67fa748f2ba02d20bbaec080a0b868a728e048faab4539e10060fe43412490ae2654804700e01280c23f00f3f20801e82b0bee06353c0309994310805a420f3534b0a002bf990ed50701b176408d809217a40803bf00f90d80d0695f98c8dbd506a700f57f136020511d0b0600205c04c0102c9492efec04b716e220f408cb0f8d16adf67080fd002f0a50a297a88f05468b706090fb1abbbfd791f920e44fc661eb4908c0dd1c791a624044206390a015dc5953d4f209c5b5c91b619f60e5f0000c3500bfd0efe21f56d4b3e0b0ded6490030800f2eb3f1a4c47600088da0e28aa26bc9c710270079a2fd14b0526ec90a932506d200e007f85357e05c983a018074a39a2d3209438cbb0b2e0c40d50041c7b7cc8c81ae932ca3a0b5ebbf09b62047ce0a7c1b03e2f70810d600bebd0bb7 4) (dagTraceF (m 696) (s 696) 10 qxY)
def qx0 (j : Nat) : Nat := unpackF 0xfff234000000000000000000f47226866cf8000102200000e152e58e44f80000012bea44f84135040cc80010032bea44e250240c45e8000000207a04b406250604c8001802006a2092126d0604c8000002207a008e166c864548000000006a008050200c2488661133203a2c801000800088000122007a80800000084088621012687a688000000000a8000102207a20e0512a060cc82001020070a8600002000030000303216bc46934200417e000000121620e4010048c04a8001102207a262010008c60a8000002227a442000068800184009063bf2662000000800a8000a03207a641b52f5046fc00000000060000b36240617e0000000206a00080f260616d80001020022000e00244e65c8000002004f000400000000480001060037e8040000000008000103483ff80700e10614d0000102205f9802463705d7c8000000204a000200f40445c8000000006a2001da2c0c06f8000102005a000102250840f0000102200f040102240073c0000102003f890100340404a8000202207b0d010000002250000002214f00010000000250000002214f80010000000220000803290fc00100000000200008002343c101000000001800030231ff8d007b2e261ec80001020000000056b7845de0000000206800004235054468040102226a040040ac4606c808010223bbef004000000490000002006f18004000000000020000200a2e00120304041800010220ffa6001200061418000100003b840010008d0478001002602a640010000e0008000206287e8c001000002408000000205ca0001000000010000102307ba6001000000018100002217a84001000000008100112003b80001a250414d0000106003f88000827010049000102a2af300002c5000088000102206a2400022f4100e8020102306a020002256545e8000102206a040002246404e8470002b12a0c00022404006c000000206a0400022204249800810620ea0c00022005241801110620ea040002200040d800010120ef8400022000006800010201ff89000220000010050101009fef0002260000f0000902229aef0002060800e8000a032a0fe2000204060028220100017ba40002040100c8020202b21aaa0002040000b802010325eaaa000204000008020802381fa00002060400582000020037a20002021008d000010380af1800020002406a030004232b240002000004c8021002003fa8000200000088001802203ea8000200000058000102003f84000200000060010100011bbc0002000000100001010487a6000200000018020103008fa600020000000800810720ea3f00020000000400020202bfae00020000000000020201bbff0000a0000048020102357aa00000828040f8000102736a400000a8020008000102627fe000002647e4e8080102626a40000024014869000102a0ea000000240010dc020102b00a02000021244468000102206a05000021000048000102317f18000020060208000002207f800000200100aa800102282a0000002000408800010340fac0000020000068010002202a80000020000048000102a6ae90000020000068000206097bac000020000030000302248ba400002000001806010001afcc000020000008000106a8aa0000002000000c000102209fa40000200000000a00028e8bac000020000000000302218fc0000020000000000105212fc00000200000000001012c7f8000002000000000010104f580000020000000000000203ffb0000120840b800010220fa2000001a0046a8000007882a1800000c4c4068000103207fac0000040c6008420103215aa90000040068f4080102620a400000040000d8000102207f000000040000e8020802222aa8000004000068000002216f0c000004000049000002a23aa0000004000040000106a0af80000004000048000103a0ffa000000400000c0103418490ff0000062c04ac010307a8ea2c0000020540680410062a3afa0000020040c8008107286a2100000200201000010a35ab19000002000040000000080da6000002000010000903200f800000020000080001060a6e690000020000080201060a37bf000002000000001102a8af0000000100003800010281eb28000001800000002106a0ffa40000001828c00000022a3f68000000080088001000223a680000000d00e8000000222abc0000000404a8000002006e00000000040008000107287ebd000000040008000403015fa90000000100080000022a3a5800000000601800010a607b400000000040d0000103210b800000000040180401030b9aef000000006088000002623ae200000000201800800200eee8000000002008000000208aad00000000340000010ea0ea2c00000000048800100200fba0000000000688000106a0fa2000000000010800010480ff800000000000e000090128ff460000000000c0020002227fad000000000080020000327a06000000000068020002337b890000000000780000026a7f4c00000000005a000102283f230000000000480200023153a5000000000048000102080586000000000048000802008a8e000000000040000a030037e600000000004000010720ce00000000000040000102208f00000000000040000102081fae00000000004000010080f780000000000040000002800a270000000000700002012f86470000000000380102012bea6c000000000028000100a1dbef000000000028000002237bc0000000000028000000215ece0000000000200b0a012f8bc6000000000020020000301826000000000020000a012d8ec6000000000020000b0128b7ef0000000000200002012f0bc0000000000020000303009bff000000000020000003237a38000000000020000000337fe1000000000020000000027ef000000000002000000001eba400000000003a000002003f8d000000000018004106a0ab2400000000001800010200bf88000000000018000003c0fe48000000000018080802205eca0000000000100003023fa2620000000000100003063f87e600000000001000010600eb2200000000001000010200afe400000000001a00010329bfe500000000000b00010003baa600000000000825000272beff000000000008021002311ba900000000000802000008862e0000000000080101008aa722000000000008009202007ef90000000000080011070a7ff80000000000080010036078680000000000080012000033ad00000000000800010620ff2300000000000800010702bfa100000000000800010780ee0c000000000008000102b0ae3a00000000000800010280fee0000000000008000102005fbd00000000000800010000bfeb000000000008000108003ba5000000000008000006882aa60000000000080000023b3fe90000000000080000020792ff000000000008000002008ba7000000000008000000281505000000000008000000009eff00000000000c0003048097ef00000000000400030101ff6000000000000400010384f5a0000000000005010901840780000000000001410105adfbc600000000000020010420a82c000000000000200000003fa40000000000001809063f83e200000000000008090639b7eb0000000000000c0000321dfb000000000000020102281622000000000000020002300b26000000000000030a000840630000000000000103010cbb840000000000000101010c93ff00000000000000c102007be00000000000000033012befe40000000000000011008892ef0000000000000010000029cf000000000000000b03658dc600000000000000080705022100000000000000050000ba840000000000000003472487800000000000000003052ea2400000000000000003033f83c000000000000000030104e5a000000000000000030100dda900000000000000020021b3ff000000000000000308007bc5000000000000000105288fc600000000000000010500bf98000000000000000103a8ea180000000000000001038390ff0000000000000001033d33fb000000000000000103a47ba0000000000000000102a8f7a200000000000000010200ffe80000000000000001020037ae000000000000000101038f0000000000000000010100bbff000000000000000101003be600000000000000010068afea00000000000000010021efef00000000000000010020afff00000000000000010000bfec000000000000000100007fa9000000000000000080007fb900000000000000001625032f00000000000000000501abe5000000000000000003acffba000000000000000003297a3800000000000000000238779e00000000000000000213773900000000000000000203beef0000000000000000038087a3000000000000000000853ba200000000000000000068ffde000000000000000000227ffb000000000000000000217fff000000000000000000131fa90000000000000000001c3beb0000000000000000000777fb000000000000000000023ee700000000000000000002eab6000000000000000000005eff000000000000000000007fff0000000000000000000037ff000000000000000000000000 96 (unpackF 0x18a987a3e1b8c43e1d0035828f337ba9cab7001e05c056c0747aab0019c9846870b81a0051038ea4f348f46cff00000b0000317974ac792480042448009839000c86442363b83af618000000064be592281500000e9613a48c70170f48cda6a0011e522c921747a0421cc400151142074613a5ce397400062871213c00e10a834f4f578128f2000d8140101000b45ca6748940e9013be14d084380800004e99cae1d1c800001e000585e2000114001c179945c005d0010a06721a1fa8f1eb0c5e05649f488005784c001f2586ccc7c000004d0b0f938bc850b001940061801903601879fe5d2fbad00003d0d86a3d1ead07c82002340074310840e12281f400c422b486c013b96800091ebe0000036a1c000131305a6952b8742800409c0f490349307a4641b9800d10000030e962c185ea8268587004490f4022e002800045003a0d45811b1c002a0dbb51cac228bc8e4a000c801107f9208aab37000280017948a0941c80068450000002c71fb5c7673878f5d22e0033d92eb57b64004b26af9d8f25ca90ee35838bc40486380018006a9d117042480000a800000b86315b9044bd6d21dae521d8c53e080000c5e00788003637003907a3d74af154012a1412e3d3011d2a57001b05c00001d16c9a078b80100638000112000f40074460f9445f1ea1c0a2e008bc8a0000002104513800a400378bda8a415069fe852b8016c076bb1c6c70130e4943e1e1d400004005846ac290588a625b9156c008623c003d740007501000811052560306e003693002000b000263d003710e00869289508020f400f20b3a546160601946a93b044010a6b91400d85c3c22074381bc3c7a00074280028801329672001081f0925c00682536cde493003940000021c5e4c1505c1ee9028f4540038865d200003f2005b1421e0600173bd302f40a60000000334f66701a1cb8005b8749a7674ab82e3d080b8004017a1010df7e3006c8a06200e600338005c371e9315000783a40071171a08a3d38409d2004005d282e003c8001554800da2e562d50e110b8b85c770c284003c04180f800003896e00359e46ef44a000863d00245a049002f88c747507892ad7d00000000021c8c0076800001e7d0005c0b101b520007b2b04c313c2308ce817a8d98000031e06ad70b75c088360142a290685c5a000037c1a2e1e8003e8b2005800d8891183a4f2b2f0086d570bc7a007480000cc0038c100517129881732001583d6505cdc2e000002c00001d0d4531eb9c000065b5991072bb389a5574801cc693142c546c178003a73418bd420017800002e4ab44920212bb87a0017801fc00371c16513229ea12660896c5c79621bc0487863de089b2287df2001b8004839188cc505e360b99c000e231e2be30810ae1b0023c0200290002e1a02000963d1e838000012a786cfc0018c0001628008263001d0e47700115c66a7b84400a00002000604daba1a003f0003a0c0b008007b013c10e27438002e0026438360052310003d0031c00450015dd24a3d8014a266ebd0f6c7438b84e6d0b138bae903284b21f3f9dcf62e00259820017800001d2e95c1cb07185c929e5532c00747911800080a295c89c2836d4000150018eca3980c00590025c000017000d61c00075a64c6f000050751148f42e528f4947e00000acfd1cac4e800428c494510029c8a1d000010c3c0e801ca3d1f3707e0064001c6750035d320d1b2887a00318e4741b05935e0eb002385c7a7a918c6003a001664574c1622871c05df874831d01af00288d9ee44039084626e2ec5c02580004e2a0011014005c80008372a928f4dc5f92cdc00570b872005d8a800b57f0002632640c460d2052d02c963f80126c073b787a004eb3404870021df0b31c8007a37578005c00369103c3d43800b04d20801f6623907d60c400364a8e877a148c0074800b4f125000cc8a001d1320000001fe8d680f402b136a3530de34b0dc2000000000fb000f45e00889694e910d9d0001629858006512000b85700000a4363d90d9261313747a5010812143817918426b050bc382e000016676000005a00000d058bf0f000001d18801d8e11f18c3a5c13820584751a245893002e43ce4159dc0045000585ce722c14009c338c400e0003860c8700000da1643800745300020102f410a03200148587a522b8350e00258a81a310280000e74421c4e1d632e062bd001504e2128bf0009f22be85c00001d09200322c8004b84a0493020043c629a 9 j)
def qx1 (j : Nat) : Bool := dagCheckNodeF (m 696) (g 696) (hintBounds qxX (qx0 j)) 1428 (dagTraceF (m 696) (s 696) 10 qxY) qxZ j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qx2 : ∀ j, 0 ≤ j → j < 1428 → qx1 j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qx3 : cert 696 :=
  lowerFull (kc qoA (kc qub (kc qc0 (kc qog (kc qc3 (kc qdp (kc qd5 (kc qd7 (kc qd8 (kc qd9 (kc qea (kc qeb (kc qec (kc qed (kc qee (kc qef (kc qeg (kc qeh (kc qei (kc qej (kc qek (kc qel (kc qfU (kc qem (kc qen (kc qeo (kc qep (kc qm1 (kc qie (kc qnJ (kc qpT (kc qwW (kc qeq (kc qsJ (kc qwX (kc qhM (kc qnr (kc qiT (kc qwY (kc qoB (kc qoM (kc qoC (kc qn3 (kc qwZ (kc qq6 (kc qoi (kc qoj (kc qry (kc qns (kc qnt (kc qsK (kc qeY (kc qe0 (kc qe1 (kc qfc (kc qfq (kc qw0 (kc qsT (kc qf1 (kc qge (kc qgn (kc qp2 (kc qh4 (kc qp4 (kc qw1 (kc qv0 (kc qil (kc qjE (kc qw2 (kc qw3 (kc qj9 (kc qku (kc qxb (kc qxa (kc qlW (kc qxc (kc qmu (kc qsR (kc qmz (kc qxd (kc qxl (kc qmK (kc qnl (kc qnA (kc qxs (kc qs0 (kc qoq (kc qxz (kc qoJ (kc qxH (kc qwv (kc qqb (kc qxO (kc qxP (kc qxW (kc qrM (kb0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qx2

theorem qx4 : cert 697 :=
  lowerAlias qaj (by decide +kernel) qx3
theorem qx5 : cert 698 :=
  lowerAlias qbQ (by decide +kernel) qx3
theorem qx6 : cert 699 :=
  lowerAlias qcQ (by decide +kernel) qx3
theorem qx7 : cert 700 :=
  lowerAlias qbM (by decide +kernel) qx3
theorem qx8 : cert 701 :=
  lowerAlias qcN (by decide +kernel) qx3
theorem qx9 : cert 702 :=
  lowerAlias qbM (by decide +kernel) qxz
theorem qya : cert 703 :=
  lowerAlias qcN (by decide +kernel) qu5
theorem qyb : cert 704 :=
  lowerAlias qcN (by decide +kernel) qtP
def qyc : List (Nat × List Nat × Nat × Nat) := [e 4, e 5, e 22, e 23, e 25, e 30, e 33, e 34, e 35, e 37, e 38, e 39, e 255, e 510, e 40, e 50, e 52, e 123, e 57, e 60, e 390, e 416, e 675, e 61, e 275, e 511, e 512, e 445, e 424, e 446, e 89, e 91, e 453]
def qyd : Nat → Nat × Nat := unpackForestF 0x1ad12c0381c964346e1c518000000002423648d7c346ad2978000000001495e0d169fc5fbe5798125640f96a5e48d1d925ed11b6bb5e48119f846000022c5f57149815f26d6de26c84db4336e1257924570a128445f4897d6a464852ac15f90d7d201e3c91042464895e1c5212d69201d10d6c000010d5c0000000007a6c26d2efa41481280000125184b566c8d833664851832669455899320a9649a465a11ac12584d756b5a4917c0000000fc00000000000000ad756b56b9588434b26d7c00002717c9b57951b400001cd77405a8a1192236000004a4628d78326e1097855620e95123574891c403e488d4435f488dc9a5e94db653656cd7e5355 7 11
def qye : Nat → Nat → Option Nat := hashLinksTagF (m 705) (s 705) 8 112 (unpackF 0x3e39700c0aa0044fb93ce4c3820794a18e96587e60f260014910100f0750d653e5240689dcf0a0009f5480e1302f1c0d7092abafce37768c 4) (dagTraceF (m 705) (s 705) 8 qyd)
def qyf (j : Nat) : Nat := unpackF 0x180cc925ac0644101d02043a968000150f180803008900a18bc26210ede111783010380218080c447c7c04200ef2019100190048a08480010012a0232194c81020d4e20000004048081d7822040ebc08008000018e837700c661ab8024608000100077800200106000c01420003002000010430000000000 33 (unpackF 0x4050001356440008e5048d0b01e2a0c030336002a17064f9c0a4506d0061b20e00113b2a0872a496c530661089ac0d800003c932832f2000fae81011dca02ed1e166d53120 5 j)
def qyg (j : Nat) : Bool := dagCheckNodeF (m 705) (g 705) (hintBounds qyc (qyf j)) 112 (dagTraceF (m 705) (s 705) 8 qyd) qye j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qyh : ∀ j, 0 ≤ j → j < 112 → qyg j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qyi : cert 705 :=
  lowerFull (kc qc1 (kc qc2 (kc qdp (kc qdw (kc qdy (kc qdP (kc qdS (kc qdT (kc qd0 (kc qd2 (kc qd3 (kc qd4 (kc qju (kc qqH (kc qd5 (kc qef (kc qeh (kc qfU (kc qem (kc qep (kc qm1 (kc qnJ (kc qwW (kc qeq (kc qkc (kc qqI (kc qqJ (kc qoM (kc qn3 (kc qoN (kc qeY (kc qe0 (kc qo0 (kb0)))))))))))))))))))))))))))))))))) (by decide +kernel) qyh

theorem qyj : cert 706 :=
  lowerAlias qcN (by decide +kernel) qyi
def qyk : List (Nat × List Nat × Nat × Nat) := [e 107, e 108, e 264, e 265, e 323, e 393, e 397, e 426, e 429, e 702, e 690, e 665, e 703, e 704, e 706, e 515, e 518]
def qyl : Nat → Nat × Nat := unpackForestF 0x1f80 1 6
def qym : Nat → Nat → Option Nat := hashLinksTagF (m 707) (s 707) 10 2 (unpackF 0xb0 4) (dagTraceF (m 707) (s 707) 10 qyl)
def qyn (j : Nat) : Nat := unpackF 0x3fffe0000 17 j
def qyo (j : Nat) : Bool := dagCheckNodeF (m 707) (g 707) (hintBounds qyk (qyn j)) 2 (dagTraceF (m 707) (s 707) 10 qyl) qym j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qyp : ∀ j, 0 ≤ j → j < 2 → qyo j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qyq : cert 707 :=
  lowerFull (kc qfy (kc qfz (kc qjV (kc qjW (kc qly (kc qna (kc qne (kc qob (kc qoe (kc qx9 (kc qxz (kc qwo (kc qya (kc qyb (kc qyj (kc qqS (kc qqV (kb0)))))))))))))))))) (by decide +kernel) qyp

theorem qyr : cert 708 :=
  lowerAlias qbQ (by decide +kernel) qyq
theorem qys : cert 709 :=
  lowerAlias qaj (by decide +kernel) qyq
theorem qyt : cert 710 :=
  lowerAlias qaY (by decide +kernel) qkF
theorem qyu : cert 711 :=
  lowerAlias qb8 (by decide +kernel) qhT
theorem qyv : cert 712 :=
  lowerAlias qac (by decide +kernel) qhT
theorem qyw : cert 713 :=
  lowerAlias qbd (by decide +kernel) qhT
theorem qyx : cert 714 :=
  lowerAlias qaM (by decide +kernel) qkk
theorem qyy : cert 715 :=
  lowerAlias qbk (by decide +kernel) qgm
theorem qyz : cert 716 :=
  lowerAlias qbM (by decide +kernel) qta
theorem qyA : cert 717 :=
  lowerAlias qbQ (by decide +kernel) qv7
theorem qyB : cert 718 :=
  lowerAlias qbM (by decide +kernel) qj5
def qyC : List (Nat × List Nat × Nat × Nat) := [e 4, e 22, e 26, e 30, e 31, e 34, e 37, e 38, e 40, e 52, e 416, e 275, e 545]
def qyD : Nat → Nat × Nat := unpackForestF 0x3044181a408d0c488da3a2891380d000007b5e71a338968f294e04a0000145297468524b4da214d18a4be2a34292d88d10007e3344541a380d44244e0462825368d80000545f 6 11
def qyE : Nat → Nat → Option Nat := hashLinksTagF (m 719) (s 719) 7 33 (unpackF 0xadbf5e00f582802332b608442f92e3105 4) (dagTraceF (m 719) (s 719) 7 qyD)
def qyF (j : Nat) : Nat := unpackF 0x2064aff28a1008268000 13 (unpackF 0x109402101123280e0082204 3 j)
def qyG (j : Nat) : Bool := dagCheckNodeF (m 719) (g 719) (hintBounds qyC (qyF j)) 33 (dagTraceF (m 719) (s 719) 7 qyD) qyE j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qyH : ∀ j, 0 ≤ j → j < 33 → qyG j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qyI : cert 719 :=
  lowerFull (kc qc1 (kc qdp (kc qdF (kc qdP (kc qdQ (kc qdT (kc qd2 (kc qd3 (kc qd5 (kc qeh (kc qnJ (kc qkc (kc qrQ (kb0)))))))))))))) (by decide +kernel) qyH

theorem qyJ : cert 720 :=
  lowerAlias qaj (by decide +kernel) qyI
theorem qyK : cert 721 :=
  lowerAlias qaj (by decide +kernel) qti
theorem qyL : cert 722 :=
  lowerAlias qaj (by decide +kernel) qxO
def qyM : List (Nat × List Nat × Nat × Nat) := [e 4, e 5, e 22, e 23, e 24, e 25, e 26, e 27, e 28, e 29, e 30, e 31, e 32, e 33, e 34, e 35, e 36, e 37, e 38, e 39, e 255, e 510, e 40, e 50, e 51, e 52, e 53, e 54, e 55, e 56, e 123, e 57, e 58, e 59, e 60, e 390, e 207, e 415, e 416, e 484, e 675, e 61, e 286, e 600, e 676, e 391, e 710, e 191, e 404, e 235, e 267, e 275, e 276, e 511, e 337, e 512, e 193, e 711, e 236, e 194, e 677, e 440, e 445, e 441, e 424, e 712, e 446, e 713, e 577, e 279, e 357, e 714, e 545, e 392, e 89, e 90, e 91, e 92, e 453, e 649, e 691, e 98, e 104, e 105, e 130, e 131, e 133, e 134, e 533, e 487, e 715, e 488, e 486, e 489, e 716, e 580, e 559, e 256, e 257, e 258, e 259, e 717, e 718, e 270, e 682, e 272, e 280, e 281, e 685, e 358, e 393, e 720, e 719, e 705, e 721, e 581, e 693, e 722, e 528, e 519, e 537, e 534, e 550, e 546]
def qyN : Nat → Nat × Nat := unpackForestF 0x71e237797a3782fc6640b8386c615796a349813b438c845c06a9471199343dba3d14b23f854c5a1f6b6d8708484dc85e24256292b57c90a36c90b948000000053b4b8d114c148a466d612f423a6e48f95530616e7bb1560000000a6a446d905a00000027ac6749a06e0e6376047a3772d05f3183488d7950126d674488463fc47a00424a4751370b6a7605203600000019a46c95885667f92c42f15a652c6a940a4474fa4514b26a603261000000235c650000005b6267161123191b5705304659884414134762ae7a0000001b684b4eb3554e1a766032558d70648618540f725d011c6c8e3b6f15895452996c0a1a4d00000000000054e94696ca4b5c7a6a5ee86c145c5a4ce47610425c6f804e5b612176d9473ca26687b8668a8c6c0fd35c6ffc6d73514644f35400000048814d0e5347052b6c55a3658a397c4bb3445e06727f426652d36f69336c01386e58745b21ad6a14135d17c256168b5d7552365a486c84a1256c624f08aa3572f1376ffc6f44623b769d6a86312306aa4f7d315e0e384400000000000089e26636d365000000078a6f1d7d6b65392f0c694a652b5700436a067356047235453b4635895369992b6e6c5713385801637c7350325d786d148b4a48a96f5e58187f2a574f5a5d8b412b06d9440000001af4543c846e48f35630646758745700000059e15324a03661c256000000525c6545135e05fa5192fb66663b555835707c934449d24d57a92974fa4b49d23b00414e3af8425e59364ec37d8fdd6838a256446367235b56545b665c7b6d40b92b00000078f26517f2350c695290da553d71473bfc6651901b77ba557bb3567bb2574caa7d0000005e03768fdb7554ba5d72d56e92fb4f19bc6f000000400a442dd46a76167a14db458d7a404c346c709265557d6a5d093168dc564a627d5afd7c2c3a452f7856655349446247533245875b5759ca4f0000005154684fe2671a61485fb5652de16b14145f4dc8272d656b854b5706ab4b5d7b6d14fd7a02836f77fc7891db7d65284e54fa560a1a4b6b9b62000000875d673b5a3540d25557aa67145a6b577a668873478bf3543d027c21a95278db5737a16678db5b12995400b1703d027e0c692337593248034036d1527af34b00000053b2645b746d34127d3809562d225452d3553bc366738a463bb25714ab578f147d4f7344126c6a7e1a35887247254b575c734751c46f90b95a0fc2340000008b401f0f43547efa467ef92834686427a93559a04d7bb357331a373b646f533c56798a4b64f15e4752441b02648ed46d29fb643a81397eb24a4b9b5a59ca5790da3729f46b0000004f4a4496a24d75534582c8504dc83554136c000000126b6673a23530625a28082c8fdb4572d26f16125b82157c6c604f39d25e27d03c4eb3630e534b22123f69fc6f380c5551e27e17116c2cab5d45887c0d2b7459e5630e293b2ac47639b345670a763cee726a32526ceb564c946e0000007bb04e8c815d51eb460e292701756b000000585d7d0000004b6c7d6f00563a846f6b436d598c6617c46f91d67068f15c3fc27a96c84e7242660a11660000008fdd698dec55013a6e000000690a5513da5514b56a380b47006a6f3040366b2c680000004fba355752674d1a3f212a4679bb546eb5667cb92514b35b5b605617124767c14658a35c3dea3480b064191b6727e15649d45b7f7b6769f86e00000059e15f6d82541b694b27c0544bd83c8b40277e82564819441a183683d3455fe8238e3a6e235b6483ac6547595b6f7c6570b8340293455f3856932d6a0f414d875c5763723a16101f51eb4a02805f14ab550000003874761a196a00000054835644634727314b59cb6767685600000071e13b55786a126a4b00000019234188723772d36721aa6a487a3500000033b25712eb6b6e81492f6566744a6f42606c13ea5686301d07fb645fbc5f5130363bfb4535112a80ca574a9132390a4656105882c24d1de2570000004b0a35798a5735727a80986c000000043d702b2c564bd83e930a644f9837519023693678087b7600000061c45772d26761834500000029a12a14b35f24c46914b35786323b77fc7a2f7a5b55fc6c4f5b52000000192c57174b6f21c06c00000012685613e0347efa564af144744952872a6c0b55630000004cea6682294d5b28462f7b630000008a1a5b58a12583d46e7f782e11834493945404793b59e36680cb57000000887127126a3b64aa6a49ac6500003f1cf347126b575fb46e8c68340000005192437bea6588745f31f23585135d1bec7d67b45d0000007d315269367a5ed14d92926c000000879365182466877c5a05c16e237a448c9b5100000049d24b8ee25b495b6d01224680ca45794b4770cb5d630844674e780000006ba02c4eb16c86b934000000127b5629a15a1ac0128c13554eb162652a6a7f1856324d683d046d00000053a83e00445764aa5a60a14a8a336d3ce82489d14e4fbc51380b558d626457aa6686026443405419ce7a2e1b7d0a1a4314b46600b5701dfb565e993e3ef134145a6f1fc35796683b84635b8c3b4540b94b53ba4492f84f3ce5768aeb755303670000003bc56a09b56944624b000000585b7c842a648df35d958c57126a6b05a12b6d61446c625f10ca46375c664ef237053b47423b6d000000033a6d87684472d35d0e667e7c5b7c6139365ca12b5fb9633b014778f26453045723456f00db6c30285d6c5345302b672d313632157a05a0527dea6457ab666a336a24c4554ffa74170a355dca508df1578bcc564dca3529ba641b684357ac6717485f53b2664ce56670286c34324667d95705c95483f9660afd7e4fa24482c2350000002f036a0000001d356d92c57016135b000000835a5676da4605ed702265601aa05676b84e1a8154415c6814b14819ce7203aa723c4b67615a652b726434a36c2e997c01e926679b656032695fb56d3cfa4d0000003060566dbc6488ec7627aa6f44db7c32356b5b7455407b4a8e3a6f00000079423533195b00000014e6787d957a32267e79f255057164423b72158a5464f257087e7a3ef354498d6a53326506d84434b67a5f1b4460e568006b66897e7a4eb347744d63331c6a59ca6541046d6f7b6d0000004fca3f22bb6c5e983e126a5786304b2af2343cb5715e5b59796a4496692508585c59e252413b43859d705579480000002b2868407c555b435a0360380c6a5b42636d0093441a5a644af014879b6d4ec35530626270c9566ac13400000068cb4e7e3b5d07fa5644c2375b634200000000000067b4553951547bb46a49d15789694e3fa92690da47219b6656485d2e40445feb5b21a950671c6c94f3743351353d7347615a3568534577eb587a913a448b47047a5535112619ba6733523579ab568f835a3063470000004f983f36815572992476c94b2344671291440acb60123a3714b1660041465fe8198b335422bb5c8ef2463a696f0000001de34b70725d1602540000000043475a2b742e814572f01a00000059c9665c9b645fb27e52d06f00000082fc6b07593c51634727346d3c4b6b567b456f82668e3b530b53676d567a000000621b461aa35725b16c32267a00000047496659cc5675045822db6f0000001aa25600000060d16d0f826d5fe82b57aa4f0c612492f8460000005d8b54689b45380b6b7f503d59a26b1ff94c85435d19bb6f000000324b7475c16400000045b95828915d4f5a5e2f7d6e328a6d1ff266748d6816103f0000000f5a3406a81b769d678871523afa4d4dcb5e63ba7d58746f1258548c194428082e85484f57b46452d3631dd8360000001991717bb45a0000000b00546c604e1bb1370eb15d557b5157c35551925b33195a000000000000358155110c54690d7c00000056105435ba56331a41912b451f6b652a29253b014b51945f00000064f23f16ab425e003400000086305f68fc6d61c06689295a2091360574751aa34778f5791de25506ab430000001fc1334f095c39236481335455d03e0962644fe03e58ca44798a477a936564ac5688d04c89ca6d190b5500000082294f3aab4b2b2d7d6e9e7a77f8663b014f0c692b59e34e8a507e53006259cc5a013e7a5d64765b636e66104496c25d738a5c53f3441a614400000076145896712500000039d95259a36f0000002ff26654eb4a08a93524913403aa7005124449a06c2d636629a45a59a36b0000004399274dca5b2e835673514a05d23567b26d43a3662cc1360e42462ec95a0ca2454c346e6d8365126c66029055837c6d6f895e254b6700000010bb6e01386c1d594400000023216458fb5672d56a126c575880468e3b524f3134761d6861c056671b5455795a3d704608695c00415672704621d24611204c29fa5c5b8a6c254856457560345a456f7b7e331d67557a67331b5745384639c345212c5516a82b20db48581c643352475e54763fc36c0c693300000048f2358ee25f00000059ca673f225d59517000000072e2607af05c0000008ee56a2b0a5571c06c0b536b5c3125886c6d14125f8df56776126d09b3451df04a75297c506a5d6eb56a52723f14b56b1f82350e6b7459cb573a696b61c56721ab668bc86a0000005753665f92556d925537a36f250b555132667f524594aa5c0479570833553c4d6b6c612b6b9c5d012025671b6c2e8244361854670e7a078d6e00000051945b3aab47191c5b8b8348383355000000191b470000007be85c89e04843d93400000014da6490f944000000331a6b4be93582fc6343b5601e59470000000000002731250bb16441ca4668835f26d3555e846a61c03640ba4737a15f6e9c7a87582501245780c8445929461d3357413b4f863247263c7c0000007f1c5655356f77f864474c7d1d596622103700000000000039294450c14087ca46000000303d6a012256393b7d5fea3b7bb0425deb7c2d615304e2667a937d1b3164000000000000849c761d59460000000c695e5eeb6c000000737b447bb1665130197ae34b4a0d6e3ca04e7ce37637a56b034348444b5c3dab6a628a5d5b615a538a346fad684be92f34401900000007fa6434b46d2c3a35688b57195a548f39562e90153b646792fa5a00000064eb6c73546d1cfc566e8a451db85613597047503b1fc35a4ce85616112b6eb56755786219125d079b478e3c5d592b4700000014136f796b440f7235822a5a5e037490d94678eb7c80c96656892584a254387b582c2b478fec6e798a556fc467835c667d323f269a5d1fc35b2732464ce8365ca15b5ad46e6f0356413b4726d35d7dca5d64f2554c0a44145a6716a84b3ce92891525496c25768895682f84f51904b49d0474483592ff45a1f6b66564b676e98769480547bb16a3243400bd14d19c8350000004eb36d047a575d5d6a8b636454fc6e8633473c80482c246b6eb15b5d657a49e9546d9056866b6112436630616a6573461291362548365ae05a731b6e7ae23758716e90db4780cb5d05483428056a616c7d7b0a675d3239541b4573d05c0318361d6a3416426562f46f5ee4701f6b4951f23f88304e7ce05c00000086335f7a71325fe85f14135f00000088cd6406a84f67486e92fb57013c55744d6b785255071c75464a352f057542e25688cd7150a67a6b9c6d6e2d68565a5490da3f92fa6a6f7c720b556630003d5f812f0000005e836a4a6856797b477ca37d00000038ba550e3b45192c5b794b5f3fc27686314608f5683c4a6a487a4d0bf23540a45a2fed6500000000000011935432183086002894006c2ff2560000006932348df35b000000413b4b6aea3580cd6a44237513f16066134572d05352d357000000888d68249a4600000000000000000077a35c1532676b9c555d7a6d7a913827ab67652c570e1237649b7c5ebb5600000019292439236600000079b9556eb36a77ba5d533d6714aa4b08336d88735b481b4506402e14db5d1f2a6d53fb610000003fc4624be84e0fdb5d80c93a532e7e88f26537f12560a25730c23795bb4565392b3c4b450d912f14312511b45200000030f244832c58191b65754a3489e02040f24482bc764eab481aa02e2c246737fe7a37a56300000000000008a8347ce57a7b0a3776b35d17f35c81f025041c6c00000000000074495e64f04778f5695d615072d36b06a82b0e637e3bb13b5e993248ac5f129018652a66129b4746c3512f1c6b7bb1421b6c5716102760d3618871472a82466f406c46736c5c056200000006a92b390a6411b12b54326427e1446e4a644ef23b09196c67b1608e4a4576147a00000083294c5f435a3c28383ddb561613570dd81e0c695b3c0b6c5ae4571e8d685b604696e14d5333556e692c50c5670c6b570fda644a684688725f90fb4588ed764eb16e6ffb577c856848a9611fc56f51905b5302564cec571bb12792286400000082bb6d8dac56464a573d72465b62575cc04419cb7619995f83205c7449660ccb4551303e59cb5a232234000000000000545a3418d86c897e7251346b961a70254b656d94658f50642342564f5b6d41557a432a7c0e8b553c4b5f49a87c0f123438b2464ba1402df56a92fc6b50d8448e4a65380c6560a46d475c5e93bd6896b3648229432f7d6f37f87c38b1463afa654c695800000061835d6f24600e145514b05731a94d76d925216a365f1a442e183e06a84779982a232257794234887146126a3587935d4ce8471a195a355c6490d93f4f1a631aa02c40a25737db6c469b6a42e45a8aea5d3062567609344fa34485484e0e3b5d7bb267000000436b544f0d6888745786fb450000002be81e2643455b89284f635d20445a8125707e9264188a444e1c766e814550ca5567826d91512400000017f36c38bb573a29445fbc5574c9345103560e667a331b6729f24600000056d8221cf037587b5d006a6722135b02936d42d022854b5a5e703e5613650d0b5764ac5a8dac5a0000003c4b5b4e735510ca64822c5b618b448e3b6e8aed6971c34a6eb25135e14d0000001f11320000003d046552735535db5600000061c35780cd670000008bcc6660a34783fc56043b643dd25c5305671be57d42606e3473565b706e00000051306e028367380b4b95056566c03259a04c92fa4239c24570d95c897c7a6e4a4606a9378efc6d0000007979468631330000004ce466162d6888ea44897c7684cc5a557d628e90568c9c64747b5500436700000071e137531a370000001b6a565b28540000003343584f2b4765345295bd76735346732256000000495b556b9b6e4ae96f4592365fea5721325d1820663cb364854d673e7a57863057798c5506506036bc5657f92a46584840b82360116c0b536f4eb45d38406e77882400000027dc606eb05f6d90546e4a6626086449d35774796c4da061048b4e0f404a86314a000000487345670237000000000000145b66875c670fe34e347b640d4a4562115772d56233b15e587b4583fd7d3bc57a39c34460606428a47d0c6a5f1458351d7a5d02856b23235635885f33512f7b827635dc56850b5500000046c03292fc570f72573c40560e2a3718b06667aa352df15c3bb3458a8248000000652c5a00000072fe7059a26f269b495a6a3441da348c9b7551914392fc5b000000584c577e10568f3c560000000bea544aa35d30c23b5b635a72d353053b4f239c572c3a670e29371b0b460e68342c59255530357b825c87907d95ea5538bb552d5a446eb36b3833612dd26f86345700000094f455126a4714b34583494f0000000a634516b8440e50460c694b00000019ba6f76814e69e854359b5546dc7d7f796652a2461c8356448b5716113b691b650d081950d94457c23f5658246c604d331a6780ca5d5ae467000000254c5706a81359a14129715400da340000000000001b6c5b62115b4dca4b5e847a00000007b92570aa3f4d384c8631473a836670525636b956584b56511b55000000392b4476c26d2308241e9464474a66813b4b8fce723fd03e5c023b70aa4529c9324ceb5767dc5a8630273c2a346218461e594f8ef24435fa378bcc5a8bc83069cc57047a5d83fb7678f5788e3b5f52d45f146246545a3586302f62103252d45560d35d585d6d3ddd7d481c6667c3474142464aea665b592b2955650000000e2a4719947c23205a57ac6f7d33572892665662666d9455473934533a6f3fc362004366623a3f7323561611571dd06c73f04496a24510835672d3453e7a55789b784ce8460000008df8324f5a6d3bc4768632375fe83b2f0064191b4f00000037915f1f6d6637a16f583a35769a572d636788734b84cc5659e46300000061c064519247162d748fcb7e7f4264592a477ae23f7e8a648f384067556a50d8488fdd6443e56346735433524b8bcb5694f84651924b00000084996e01e04692f85a14b16a1aa3655ad36d92fd67145c6720c57a0c6a3b798b6d38bb5b0eb36752a346798a5b83f96a507044254c6b2530463061561d5a3459384868835b0000004c0a76623a545fe8575ca1576eb36f86324b67b16254b2547d335b7af34371c24660a23b2dd36f18b01e05245290fa44331a4d54727d18aa5531b14a38e570079b550a1a4f0000008caa5d0000004dcc57618b4503fb5d4269254129527a312518b23781d35464796c9582541412472fa134688b5f35767a90db5b06aa4b838c7580c86a29557d82fb677b0a3549d25b90cb5c0042565134674a6024759b7c7ec14651924f187b5a5fea5f59ca6d00000083c0666b367839d34e82be7614146d14fa440f7c553c004470525d0cfb643a702c60a26d615a4d6d546d5d686c8df56a86304716d24588cd6c2ac3760ea9503aa95e06736612785600000086335b000000854c5b407b46279344209345798b554dc92b06f97c3d71250000008f3842127c560aa1451c1a457ae34738767a38436d56913468d06045025c23706c30614e7e1356798b671611530be15f0eb35146883458eb46622c75854d6f5fe82f0000006c645b40b81b07b0667bb35a69023538ba57761d60622b754dc8177c736c38b4551fc13e64aa5622dd636c6243331c5a00000033b23f6ba46d506c512f1c6f7321561be4655b8e7a7889461431395a60646ffa57386c7c0c6a3f191856145c576e2d695ae26465a84460c36c86313b96cb474602420000000000005fbc6d8632574be16437a26f538a3500000019592430603e7ae25730295d30615a52d46d6531575130660000001d7a5f52d06d1414557099717c345559256082957051326200000029345a37945e11b2573d057d53003616105735ba6492fc6729517e00bb5653f345875b5a581b643bc266598d662f7c555c73438630461f6d647ae15e3e8a5683fd7500425a3060661af37659e36f50645400000060a35d86314b60367a16101d0d0a57822b5756203859ca3d00000020946e235b7e31f36e59e45353005a06a94f5ae246000000712c5a1b694f72d35f8ee2533d056d740038429b551aba7c80c9225191573226720cdb545ca13773784455336692e92f0000002933565b8e720f9b550000003d71376b9c7d2d62530000002de06f1610377bb45b6a325e16105f4f1d6e14124672f01259ca4708a92f5ad844531c5796215451223f96a2470aa12589526f0122668e3a6293505672446b4fca5516286484e02480c94868fb59380b657a2a6766c3473c4d6a419c600e50544ff92846024e0489617da94d2d636a798a6737a26788725733185600000083ec544ec36535bc5a8923742d625f38095a38335706c85c3a50546ffb5d30623a8fce7a06aa47966b45123b5577cb6e3a823b10457a7d4235652c5b8340543ed25c36d35d459c500000004b3b4588704610bd6d1a5a6514aa3793dc5851925707d47683ac7d2e846e0df3445feb5f00000046384e2582741bbc7011f13d19225124c46d2df0663a84660000003b59347f786e37a3679622548470342b88222de1638631534ceb4f426162593b4460a23736b56072535b68d8565b64673e895f14a86d05ba558e703407fb563234665e504516125f0efb54613a3a556d6c930d656849460000006eb563254c5b0b404c13ea54387129126a5b19a36c5a086c5ae56764f0461a19326ac235798b6500000065312b3fc36e1af27674f8471cf2371fc1323872760174676bc93219115e40ba5b92fb6770cb4529a257794b4b22686c00db545ae25695057d19eb441a0b4819b8354e4a5656781c83fd650618344dc95b6c612f00000063ea61531a47235b7c5dca51124c514e1c7e25482e584a663fb27442b2353c846c388246104a5b00924492f84a48aa6312934516794a36d57167b16e4eb34b789b58380b6d361160145b5a8de05c4e736590b93a00000023456751326e33f14588fb654dc93564f2377b857a7bb15a5eee7a61c367191c57426a444b9856531b47192a660000006ffc6705b9488eaa370c6a5751e56539c24417cd624ff8248da84e0d9155577b5614593900000042092500000070901c0c6b5b40b94714134b06fc7c36c3450000000624570091456070648633570000002ade7828a47c6d2a568b42450479371de247849e7a65315b42667a0fc23593214d597c6c27c2552e8256585b7e1d5a3600446b3bc27600000032405d1989608f81457db934929a3f0b515376b36e82be7a68dc5a900d684da161546846431c5675523a60ab601f6d7190ad6a3fa92422b146519834463a6651904a40b85e875b6f00bb5a129b4395047d3fc67a8aed6800000062125736202c15aa5c0000002d396c61f2445e81665ae36700000088cd7087092561c3473351476e9c7635947812eb45744b675481223cb25d07d24514b36b00000094f06e50a6725b924488713f70492534423569ea416eb56f78c86e07b56a506a5559945d5c70360000008dab568df15f0b41553df132410c5777a3761aa3676f7a6e59ca3760106c2d625d2da23554e95418b2671da87d72ab6a6f8b4753003e1a5c65371476622c7489d134652a678bc84032227e0000001d646a15215f16a8273963450a1a5b22b8607f827a0000008d7d7a0124670c72350000001aa16e53025a355b6500000027aa676a334e14e67a380958966825854b5b80c82600000086315f00000084e04495bb5570525583fb747f6235487c69380b5b8ee25d27ac6f96ca3b1a183a2a2a440000006d9257145c564ae96b79894a854b6b83fc6a038c7d3cea767f836c02834586c96c061b7452d25f3e49563e1b4585f25534725721057c3065670000002f647652d35f49ac7d96c92f46dc655b62471db8460df0446a5b503e7d6d00000080cb4558fc565482352d656676d92495046586ca372ff46a3a846a78da5f82294b380c6d3e895758a84e04795b79ac562a537623215630645767ea6c41095653005620914459a2670000004281360000006c615b14b36727304a06aa3b000000854842961958000000129b4b00000073203c58a84c0000008d104c1cf1334462377a5957532c7e854056797a4700000062095674626d8d59458fdb5d254b4757ca5b60a25b06a8175c016a03ca55854b6a8919340000008759290043575b645747515500000054eb460000000c6b5f51e07e8a40340c68460deb686ad46588713769c8564be95524fd7a4bfa557bb3662272341d795b82335c849b6d76726a652c5654f956929b5b000000038c65557b5d54145871e1270efa640000003b18682f026667b46d78db5f5dc35a4219366f4026331a5722d9537c306e1d59647f883012b35596ca474f7144778a44652d6765b4605b6356474a642f006a5c9c7283e8347e506c4b8d705300662b286a1de34728105e960960199b456d825551045a47501b51902b0000000ab124384b455eb15f0dec6866c34b8b686c679b5535123527a83728a36406a92f92ea5548ac5d15036d0000005ed25417d81e6d625501212922dd6b5c734f7e3b45580b45000000192a560000003bc95c68c8667c346d818a3558e8468e615b875a6f2d49451d7d6a63123f26404405935072534541067a3ddc7575f452268b7492f85767114d34701c0000006c634e3cb15a2a2c6e7bc376000000669a54048c6154524a677a7c826b5d2ff456000000875b6783d14410845a6eb25300445b5c005d83fb668d7c7a0000005eb05214ab4757ab6718b2352b747a77892576cb4572d563000000000000557a6b000000854b56249c6d0c6a473060367324572f7c6d5194536f7d7d34346b1b03640a146648ab5e01246b83fb75918b55577d7d3d125c6e394c4af345331a3b00000014a86c0000000000006fc94d73fd608a1a5f60c354167c6500000088ec6616123b5fe83f5659240670563c2a3514ac6d0b505f390a660e6934355b6d95c354906b76870a443bb1374e1d761b6b5744813d00000059ca355c9b654f582600fb45006a577ae25593b85c1f6b6494d05423c46486334b52284652d06351912f91d87c49d1565fe8535c40380000003cac65438b7139403e5938440000001ed9241cfc5a006d6f00000088cd665579490000005190398df34543334657ac6b0000007c33747c31664d1a557d905c00000063703651a86c93424429537d77a57a584a560e13478d592700000012ea3661c467207244688c5359e3426f8b4b19e94416102f219b653f635d6eb5621c0860174b6772536b59547c4a6a5600000086345f04792b00d93414aa3b25da7c54fa442a527671e12b8bcb666eb25b826b576f681e76b13a7f796e80c92a1aa4573793451612578d7b7600000000f84505926086325f33136672d15b126956767245347b66652a575c9d65013c6d174d6b00000076714896c93751912b5c9c6871e2557f7866230a6c4b9b5638a57d4ae9670479475e50440b6b7688a3545c9d7d32105c6c5236908d60323b5448f138875c5b4a60262a786c86285c190a370ef94c7cb35249eb6514aa473732448df26a65294e5fbb4775f02643ea596f7c6d0000002b427d4750256d78540cd25c0000000000003f035523e45400000000000006aa3f0000000000001fc13b2de35f1d7a57474c757901252548468ef46a6ffb470338541de23f95bb6d39424443d25534723550c356000000462864623a5551623752d36d88f01c2f036672d05796e354280b6d52d34b3fc37a60c46c96ca371d7a5b8ef27690bb6709b5682dd14075515460a36d1360540000003f5b6458e9465feb57254c6752d1614eb46d0000001cb2555ae3570733596ce45700000018b0362a0246744967145c6f12686a01246f1d33556d61453cea7430f34412695a83fb7d5fea5b4cca7d68fa554c0b7660a35777fa6a6920682dd3672f703859e05f4b3d675d7c5e22886019bb67849c7a83fb5688714a7244671bc9453d846d00000000000041a4688f794844c255005a6d51914776713a40b8522fa0340fd244630c5e6552452de0676e007c863037174b45557a3b0000001cf03f8d1b540d514e6ed16d5fbb5f6b9a7e407b593c804441856867d85a835a444bc56241d93420c37651635500000074bc580000001812440000000175638c19488c9b4516aa47533a576eb34962525d875a577a703e4ceb475c056a49b84e6936704dc94765446c00000059056a378a3f0f724b828b5965734a14b35d0aa2448d1c6c5c8a7c71c34677f86a8f3b564eb36f3bb1275fe81b3c4b5d8453551d1a6d5c9b7d0f1235929b575f2a5d11f244475c5214e670009b5485134573385400000083d1366b836c00000034912500000025125496c8428fcb7668fb4a2d004e6ac356652c67355c65047b45670e76487c6859cc5b0fd56886301f31684654312470bb5406a843652a5682f94392fa5600000017782c1ebb6d07846676813495314265294253046721b458914a4557f922216a3a7989616e2a5d00000007d46696681b09b35d4c9a472aa15e34db7d52d35d55786e000000254b4f533a674ceb651be46d006b56613a3627e164506a57000000875a5a1b6a5a000000875c6f623b6582c36e0000002d625b9358564dfa4c30604600000037f87423e254134a550fd956744a677cb86c585c6e40b92f07d3455eec7a44db7d7dfa4d73815460a24b5ca13b6ce45b563a6d106944616c6517736648a96323426683636c7d3c6a2bb26d92f84759e05348aa6d0000000c6a377a5c522893512c3b5622103f02826f08a9550ef0442801665fb37290d93700000019a35454815a0c6b47436a744c9c5580c83661a45a2aa25751915b2934560e66728fd2643a696772fe7824a846189c6a40fa6d00000087936d57b0640000004f034506a94b1a1b67131a7c7bb45603245000000095ba7a0000001f2c6e00000031686c7ca3652bb16c6c625b00000022115200000030604e00000040b8390c6a4b1bd474000000857364082d6800000047595733185a0000001cfa5689ab7c78f35d663122584c678873575de25589e06a81e36c3a9c5142692452d361845357798a37000000358857190a4746bd7a90ca44145d6722db675c8b7d145b6f520c601cd25578da5788735f892a5d744b6f12eb5b67b2630000007bb457495b5d68fb4600434f4cb348533d6f64f34b7f782c08a9470a3d68789958798a6b7253577f613419bb6634a6781ac048331a5b88d267000000404a5d17f06c40ba4b8e3d630000005e35680c02443d7155190b4757ab6a1ab3640000000000004535783bfb4493ba5c88712f0f6b7c355d7c30614640b82b14e57a2b8a398d826c6cec560d91353ef03459cc572b72650044677bc276723c560000008e904669323558c94860d35506b8680000002dba5d1fd85c38416e192a467a8a6c40135828a36603a56801746f44c265723c5a1f6d6c52d35b8925690eb136584c6f4cf83460326d5150641ddb6d7f827637a019788c5700000035bc5670392f1b2a5a92fb6a52fa5d3ab3541bb3456eb05333192b1c0a6d69981f4d53444dc81f0a1a5704792757016d48ab5f0000008aeb745fea3f8f395a00000050703679e2568bcc6a71e25700000068c354000000149c604658440000008ee56b7c593812686614224428ad6c52d4573a102e3dd966620c571dde7a770c6516d1495fbc5d59e46b0173663e4c5719c46e00000046c8464c3245811c6059cb5604d36c14b353079a475de24d00000000000016fb6c235c6467a45a1a5b6540b8137ca36904735677fc6a649b647c735465435482fb6f3ee94800000000000070523e5e003552a46769b3444b6c653c3a6c64ab565122570ecb6d0000002adb6c148b4642d23b1d7a534f0a5c03ab6e4b702860705635536c235c7d86315b80ea642aa23f5d79615a1b6465d1644ce04467ee7a5b706c07fd6553034706aa3318c244126c675fb37e8b41271fc56772d15360d35727335472d15176715a72d26b90c964286244331b667b93640674563061360000000eea455fbc5770293539425e0000005b2a4638306d47592b00000090fc6e56eb484ed9445a0b554cec6b738d6a330e724ce84f6be9228a387c798b476e5a4419186e4b72443aab5f5b606a000000674b6d000000755136854c57107354078566126a675e837d22403688723b323c545ec9250000005ae04e431c5a219c658e3a6300000085936c914b5624c461573864145b565c346e5a546000000040ba570c695348f36662a86c00000079d56005a2577870460d0b5b39d36a8e3963322276532c763f32478698225c0162509a748ef2662e1836000000054a3416101e02a2350000005810363a80352ac56689e351864c6638ba5b2f1c672df26628956a8e615f126a3778f568145d6f00000081e94e468b5623f345330e7a71c2544b5b6c797c550eb56a257054438b7d0000008e3b5e3bb12b487264496a455f8b4504794b7ca3550000005b61318cd937091a4736bb56670c6d69fc5792fb478b414551215e91146400000049d15a4dc94b00000001e34700000038747a84ca567039352a025e49a36d355c6d331b6a5f4b6583fb5a557923879e7a43257a2ff4661cf13b7bb36742d237652a5a95c14d436c6c5073457800360000005532351f824d6eb56e8a1a4510336447b1441644585b634a0290541aa45b00000052d347357276509824002c6857f94884e244431b563c884e48ac553ddc7d666b4507d24486da4437f87636bc5a3474576d2c56127c5a5a69646d925b0c693b541856592a570b6c7620ce704d7954448b5b2b856f51624716a927854c563ce4765b2b4a69b14437f2440000000eb13712426660bc5159e56b0e8b5d16ab4e168b451be26e2d48485f4b555c9c701ac24457883419182c6eb15349d4576f7d6d04d06c306232577a5672d56769982773c1551d7b6a01256f3d1568126b5688d36f087b7a7f835439084e738a668ae3743fc36d3ce92952d45d813b4f143035531b578f3c5a4eb97c5d5b6623223559a46a8bea643472472cc35b557d6e3235635c9c5a0f7c6d88715f000000146146532e720000000000003472653aea6c35fa6548eb6e4f1d6f1b694d757a44621b4a84535d826b55000000927c5a0000006d815400000040bc572de82c545246152357306367875a6772fc7a8aeb4906ab4f96035159e36719096c95be7a0dec78584d6f4464558aed74000000123a3f19c15a40ba350000001de237892464000000433246527c5072446f545b646ce36416a8475cec5a8da84c6d823f000000145a5708a04489e03267da5a48a86d12693980c83e652b6783fc7d13492f86305b5e55767efc5709b0564751250045674b3d6a704562087e72875d6f4d3c5849596048ac6d4f1a6f35ed7845923a1b1b40519013578b642ff0564e0a540000008c9b5d1ac1254e73598fce7e5e837572d35b2b835616123f1be87c76c67a5482573bb2556eb367104a575535676b9a721a194810ca66600a550a1a3b5f7d6888a96c65512f1021687d106888725b70525486305364f34792fa6672d566602b4d9085704423742ac4661dbc57705461533b6696e26422135712685a6d946d0000005e81680fe0660b556b54d05c9068445f61325b2b463cac6d407c6d88d14c8d59558c81519060641c836e716b4e1269236bd1340f42643942458ed1560000004dc9574eb45554fb4551934e906c767a581b48aa614214644bb2440f7255438b653e023e63b04e67486c75624543e0530c6b4b6eb3660000008ef2565fbb4a875b56843b5488715738f24551e07c85906c1bec653062668ee36a6d905550c25752f254540b662d615b4cec676eb56b24f25488d36769fc5b7e03454dc83415215757006c6e33598c996823c25d1f6d7000000090da5d4dca470000000000000000006c615f76423f2bf45072d36f622b7461546a86304a29ba563876728995684f1c6d00000044824565345e6f0456688c5b8ca4680000000000001ac145769a451a926c2f71552f00665b592f254b6d51e57d27ab66000000532e7a1414570000004bdb5a6f045a6c614f3ae8602dd04c006c5692995200000090da5701245b3884550000006eb0577ae24785104476b36d7bc86c3fc35592f85686315750d9489602661d7c661278648a507c38814624c67a353b6c0e292b86323f76723f0e445d00000055313908a84649d24f11f15535895b875a667bc476911d7e8969460c6c572892505c734b57c16c8349356ffb6794f46d923a6530624a346a6496dc686f7c5a581b74355b6600000068e2446f035a38335d16135f2d656700000092995e0a1c5b51915f76736b00000056b5607324671dd8766dca640000005eec76506b4e72d26a41f04e68db5a8c39376ffb552d481a57ca45838a64732567439a5506a81f40b95b2df46a8dec6d7bb1327ad14586303f43457e17495f40fe7a5fbb4688724b92f86663123b0000003a6a6617c56f4249482ae82483fc666f7b657d406c2feb7d8a205487947c6dbd7072fe7a14fa466ba4550c694690e46042e4567680551af67210bc5651c46b012a5d0fdb4500736c38a356110c588ca37475c156674e7902a24d00000048ac578c9246515b44133a6551925f23f044079a3714302588d26f95227490db4b0125675ae15a10bd7d145b670f7e7a7bb46b129b4f4b3b577fd5700000007bb36a6933641af67a8df56b000000770c7d7712495533565ae34739db571e4b6027924472d56f6a33665afb55000000853d6029517c88ea76670c555b605a64f247273147355b6496a34150c45662096423587283fc750c6c5f723b56000000592c5753035772d26650c26727ab6f1af27a8ef56a08aa4b3bb23783fc5a8da34768f862815a653a836759e36a0000002344571bb2374cec5b89256867b26f788956000000516255448b4b1e83526c614374fa4754f94488d46a00000094f06c4ad35d57ca5f7d3b678df353145b570000007bb13086ed6a3dd96414b13238095944605435757a0000005ae266519b6439d3428bc85a174d635e816a17ac611998528ed36540a24d0000002bea67079a3f0a1b577d424d4513527ae14627d3584ceb6d3fab5a45316420c15c0e124714145d89d04623c56815325d68db562f785a849b6200000044d13240796e59a14000000036d34557a26d395d680000009669370fb347234356000000592a37723856815a3f40bb5e85484723c5694c314894e4560f4a44126b5a86301e05485486cb5500000051e37d0c0344302d6a5e013835f24400000024e27d736b5008a344264036687d628df2665de2350e2a456ffb6f5c3244347d7d3c83451a18373b0143000000960a553a846700000000000000946e5a1a643a5046145a5b2122358235686eb25d177466798946533b5600000000000000000027036c1af3540a1a37768035380b675d63765f4257655b7c849b6c6ce156438b5587606c3442678eaa3b76b25d4dc82f14124a0000006f7b5a0000000000002bac604688561bb25500000095cd603b6266000000930b5695db7c8df5665c7e7840b93512692b78f56477d954928c575be3450d503e6f7b560cbc6a68fc5596c2557bc27e69257860a24768513728536c0e036458ba4487b8640000000a605e00000015235f3afa353852550000000000002df15e8da14668c84655525d6d2c5a53026612695b36813d0000002f646674496f554348423b7000227c4201257fda5476cb4b00000023446f4dc85202856321294643e56b0000000000006eb25f423b65813b474409257af3478e3c6d5d5b6a00db642dd26743895889225d6372366998454c0a4649d04f000000798a3b8bc8428df35f1f6a5d0e1355875c6b42f25d474d7d7b086633192356604e51334f0041667b68644463651aa34f09fb6c4bea4f2fed7d4f936d5fe8277bb4670000007d7b507dac59380b5756923583f16057ab6f2d656a87795675f45e8df2677f867a3715760000007f7b4f5b404e76cb47121b643a836f24a04451903842626a5b61562f057d0139665388381be35683f9685c7e794ccc6a7d42551b6a57000000895162235d7d0000003ab4545b636a3c4b536a537d02826745d85453b1255e84786f7c560ffc659668376c645311f1255a235552d25e53323f0000005c005c4c6b6553fb5534786a8a80481be56d57aa6f40fb626a5b511ffc5843e153768015940b5c94f85451306224c04616a81b652c6b3b646b494932078c552f056546b85c87206459e25e16636e8e945735e35c72fa6c4c31446614662f7b6f6fea6c00000055792b6c625741045588715e5b634e86226d10845648735d000000346b65797a558793456f7d656e5b44000000355c6689545d22ec7400000052a25600000002f85c1ddc7a18db6c0f724f6eb05d4e83547673673bb34759a367930a563d036e5fb57d4ceb676b326c7af34f0f786e6a5355506c595b656783494b11204e8bca566eb15f53b9487a281906aa3751905312eb5f1a5a664eb35d06a83b83785a0521366f8b5f20b12f5fba6f48aa6f0000004f1c550000000000000e38648efc6572d15f72d351875a563319567bb567849b6e7f846c0000002b74682d336b0cb34815235b453a4607fa76693035000000000000219b644793441c3c6c6933540a195a23981c0000006f7c7e1b8d6c8a0246650c5c34423757a825456a56591d6c00000051c46700000081714d72d2498c1a4419bc675d92358d636471e34586d94830635746394e464b5686325b73534a87b8268043651e594b72d56b96056a60a3551269498df36b4ea84821db6c219a651820445c0367657146000000835a664dc92f000000607044162d694e4c5788723f2e834490db5793546e37a16786312b235d6514106f78f3454a626516db7d67023f7a7032 13 11
def qyO : Nat → Nat → Option Nat := hashLinksTagF (m 723) (s 723) 10 4828 (unpackF 0x82943bc4c514f4dd29fb07e4b30700c70a0da863d9d26dc050fdc640a010095c06603b2d79920ed60005890d834ed9ba84809062f019024382369bcd321f2c24600a705dc17068821e6d7cdf5133b014b79062603ac1512a02afccf138df9a084dc45cd3e70e308360b3f90a147690337552208c0cbb4024dabe3e0f704ca7483f5de40b9d47c34072f42681a1bfdf1f14930dc1b774253ff1fdf8aed3d806d0a010f868591cc4dddccef063c4faba78830bf6720001b055e6795480c040f976cf40bbaebff360c3c66dcb30c2e78e5c256052abd062d798c090b60866320d750486100095a7b763b5a894219504526062264bff054e065d779b0409ae062dc82f0b7f904bb1a62cf0733a50d32030179cb0efb00b74cbe0e19b72c2e03e007cb0866bf07ac6fa590c2bc778bac466b332cdef8b068c0c40a817ea77690fa351777d9b9cb81f6ee4d8d3fd696dba141c50ef7f0b04fe0d0a0530b364827846cf490c090630370d308024502e4cf230491dddd73004ebe197ada539750ea92f95aed36000895be009ca8b8bb842bb0283b9301e4394303765b40449116fe09e90e28f044da0097e0b7d400f7d201e190200b7ab4027e3bc0200e05f6814550d60e20d3ee67cf90e20eff2787f003ac01aa34e380d4705ba02b860508a0f1973037c6c020de5d0925ea1f60ed607a08303b215115900ebdc7782bf53447cfd07350d1bcd99dc4b253af1413fc21940565f70b080480ab10da02a26ea896a0a3815cc522990509895c61bedaca33d7070cac0c0d0e06909094d00dc0e814d89b0acd89d006e95e0032c0a5838f8fb200b20b70385736e9ceef615e309088a3e2f09f4ddf6f7b47ffb308ab075b2cf8c712268c36a2809582ec758bfae42571fa4eb0b54a232d67e83045da2e848cb77bff50d9382d840dcb506674162e3063474054e89200dcb04f6e254fe2f600f93eb0070b2a1e0190670009092bf00f707806c9151298fe3075f0c506e8d8771098c1c2872791002afe98400982737c963b3266cf7239276094c8a208642091e76c2b6fcebccd0322ede2cb112f000e273ed1cfe8a4006a2ede87e3edd4c6272c41c0cae1bf7f80bb63d8f4ccb0415f366c1f6087721751f06b6007f0f81dbc4c7d0d41ee1c220ae705720689c40bcbb02d1ec0b0c0b0690a43e9d45240680ba5047cbd802606f29c151d607e0cd03b45ac0d9ffc016809bca1a401d1d019b99f5563904d00dd1a2bda54af3ba92b0c875e0e7b7aa03970e0103a8592096e0907cb021095845d1389031076830c5dc078f7e8f64729ab55b2f0c435c001e390a2c8bd26e0d9ba9b7e12dda5fd9bdd51046e74741728d3f4a53050a3cad4c0cf3204bd57cf805700de00cd893aca3015566a7ecd78d333b90ecef07d8173c8a15f063fd905ad4b45468aa6ac8ed4e4a60a0864891cd4937d1152b370c482a136f480f5ff23aaa39cae88b27a101f030f2d205e907d89c718bb858d5fffad8c0cf9534c8c32b759c0324ce8124daa8397dc5b87004058302124a0810542e98580f84cf4939ae82e36f4a834923af0d3c3923d0b26f71f06db5c538d18fd52e070207b90a9aa3e39d295956191a2a8d7d5b1729b28a66275f06911ada4b0ed23b2a377ecc9095c3c558a98e0119bcbf8046031e41ee5a1303302216f41b2f50e742ee5a9bc070f106d120479c07b91a2c879a51650006ebc10c1fb37d986c0930a8697088685347f537b780a637920baf06070fae04f0adab012a362a522ec67a1ef0d3f9e837ce9369a1cd55b3976b76e046d0986a0f216ec6b9e5901f3f14d62fa200811d1b33e7ba6020bb25baa4d0aea64ef0b8e0b7409e0f6910705b0bb734b26e0eaa0721a09db6e6d2410b4ec3bf3790fb2497708a14ecb953188fb30f0c3300890701a0bbbee5d065a89d701b6c0ba6607031d98be33e32e8abadcf0476bf0ef42c0a70989b4d28728faf9f4ac957bbe80960323f2020bfe000db402e0f0e560184783ca78fefb770d52d07f75850a39902fb0885edd8f00809ce212fe13c7db50ebb50100d20700e47aaac10762313afb0c941066764c6156ac6081cd08b00c20aef806ff400e3b75240b0823c16927749db035de70dbfd1f03abd8007f0c3801c871032c8e27e3555fb2d10d61d94650a12a404dd06d1f004800b00eb1996cf0a1b8680b6297c1ca1691b8fb5d6a0088bc00c43801f145784c0cc8650704342fc545a5d2a00f6f00d0f7c699efa0e4a14b0abbedea20c050ea166aa13ce320f07ae684aff0ec21551f54d05756a10140f072dfb6ef582eaa559257002997ad75bb46400c1c93c0001e4072a04c0a7005a1208180978a298ba337804ced5d0e4406952faf07570ac7a71854ac91752b01602f5ce10d030af70040f0e5e0d80510fbb8eceb0d6c510d468f3f41ec5b50a0b70451732c5a7cb82020d5c70e8ae5d001ac742cec5fc87f69830ed22d0a8477aea9584ec0af38257104dfb596bf2a6599730da80a801010080cbe1606d67bae7d24062450e550079d12c95de99300c9413847a03e49d675fb6e3fc3c6cfe4002e29e8cb69eba280bfc40c910bb744daca45479dd0c04204e9d32f080700a56ca540461a04589f2a5030f9801f60cbdfc4b6a1cb60c5702cdfb7001f0d90035480ba4570cf0605b76396d80fe15e9574cc06bc2db7d25062e01b76501d2fad0d1442312968a5615cd06e52da7d32e2f201708c013cb32722a359d0dfd44e3f7ed173820ad00758248bcd60602069d05a9f1058024d409cb01d042637a02e07e66173d96d6d9f257d42080919aea40f4f5ce0953affebb97f744dbf7e709f5f9e68312fa09dcf7bcd5142bbf4098f0f5f6d585997dcbcf1205b3191b8a295c974ebaafddb15c0b0e30000f45971865e0b34ca00eade278c108603a5b16a01790037e0684804a4095e4230f82400674eff7b4b7df8c340ae2b8007430f4d2030bc268bbd2b6a3b193d60bbd0064d6abcbd7fa4e3b2f630e5c74799f04d685f837002ebcd890a05ad009551738f1609eebefd1bf0a49e087085288a602c4e025997a02bf3afb04d5e70079a53c007ed1ce5c3c021c71cc023a4b0a2f930d710a94067508c3ba6327bf430a82920777d1ae21aa19c062003f5fb7942c0007ed8b8a2424f79e3c0f001d701f0d6ac262957237ab511d4ee9030831002261dd0d0546da2c20cf6ea0085ac0b5d979801b0ddf734df11f1577e1600f40c74fcc0874eb0791171ddeb0374f9c904700d2682a9bd1fdb030fd34bbb847fac59247563da2364ae793a0d02b80190732b90e69060e5b82b350bb85156c170df46660cbd609af47010040908088f0d5f76af00f72d9f0db6f317a0a0761b127a716a3fd9c73e885bc82057025c5d985ffd553d9 4) (dagTraceF (m 723) (s 723) 10 qyN)
def qyP (j : Nat) : Nat := unpackF 0xffe4002000e00000000000000000000ffe6c11033e00000000020200021000fce5c24030e3e000000020220021200bef8c00000e68000000000220021202aa04000111e0c000000000200021200a825511227e08000000020200000200a00400400061e002000020728021a83a004000101e0c000000000220025afc8865000037e1800000002038182120a88070040002080000000202200212008805000000000000000000323c20aff8ca00000002400040080303a0c29acf82e8002012e38000000020201021200806d000212e1800000002032082120a80050000000080000000403008202138005000000208000000000320401a978000001000210000000020320821ade80000000002000000000002210a02567df8c00000e680000000202200212015504000222e30000000020220001000542684511be200000000000200210005004010000a36000001020228025a835004000202e38000000020722c052904ce600003be440040080200208a920a44a700000022c000000020220021e154406010000220000000020320c21ab745e0002001208000000020220021e9540f4000121e040000000000000200004026000000224000000120220421a074004000000008000000120300421a954002001000200000000020121421a054000000000204000000020025c216157020c000002000000001200000210132800000000028000008000241021ffc22c2601121e0800000002022002120020f1080003e0800000002032402128020c0400000208000000020024025afe20700020000280000000203240212802040400100208000008020028021ffd204000000020c000008020260024add20200002002480000000205a48232aa2014000010804008008020200065e4420044100006180000000207a0825aff200040080322800000002060802d7542000400000208000000020620000add2000400200210000000020028000adf2000000000a28000008020024065ec520000000002400000080200c0024a9f200000000004000000800008400001120000000000210000080000210212c420000000000000080080000040208c5200000000000000000802000004003734000000000280040000203bbc2121615c0000202e200040000203bbc0321011e9881012e28000000020228021ac010e2a00003e0000000002022040378110a8002000028000000020220021ad010808002002200040000200214237921080000000230004000020521c237861060000100220000000020028020ec51028000000640000010028586865ec51004000020a340000000203220a5e07100080440320000000002052fc25381100080000022800000002072dc212021000800000200000000000129c25603100000010060c0040000285808237951000000000220004000000029020ad3100000000024000400002252ec23785100000000004000400000000100040310000000000480000080000240006d21000000000008400000000004002298100000000000000001802010c90120310000000000000000080000020200c21aa4010021e000000000202004218090a140300208280000000202200212000a15001135e200000000203010212000a00300101e1800000002030102122808454200006188000000207a082322a0d64434032e08008000021220021200050c024010428000000020020021200050e00123ae08000000020020021a1005000c0202e24000000020222021a100486820000a242000000202224a5e0506058241116380000100202200312280200000000a280000000203a00212800306000202a240080000203f24212800100000000628000000020228021f0001f0000000228000010020220023f0000e4140003e680000000202a182320a00f800000026800400822026142161500c3001003e0000000002022002120000bc002a01e0400800000020286560500b4000000208000000020320c2124500a0020000268000008020228821aca009100220060c8000000202208212000088002200228000008220260421e55008c02000022800400802826452161500840110202000080000002228a56070080000100268000008020260427e7f008000000024c0000000207280a7e8f008000000020c000008020028025ac70080000000200808000020208825a050080000000008008000020360c21617006c002502e10000010020420011a36006c000000220000000020024031a070060020000268004000022324461285005000210022800400022038182120a005a002100a380040000202a186320a004c020000228200008020220021a4400440050102000000100206a0811a2700400002002780040000206c18e720f0040000000258004000020542ce120f00400000002082000000204280212850040000000220000010020401831a0e004000000002000000000200100080f003c02200ce280000000202200212000030000031e4000000803000206d6850028000032e40004000020ea88ab2aa0024d55c0320000000000000000000000240184010080040000207248042800024006802020000008000428035e44002400133fc00000000000000000000002400100322a00000000002000020000240002022200000081206a0c30a450024000301028000008000000025ec4002400010020800400006052c82120a00240000330280000000206208356040023000000028000000020004021ac00020d540c320000000000002500468400204020022680040000004088193fa0020002800668000008020001021ac50020000403600000000020000021ad0002000000322800000000040c0052c00020000000a2400000002002b061ec5002000000062800000002002002128000200000006080000000203a48232ba00200000002400040080206a286763f0020000000240000000000001001edf002000000022a00000020000b0656850020000000220000000020209029c59002000000020a0000002206a89032ba00200000002080000000203850292de0020000000028000000000124000a4f002000000000000000002030d0210c3001800a021628004008220342de5e6f001c010020c540000000200030a56150014008a006280000080206284242400014000200228000008020222c22a6f0010810033e100000080202270ad62d0010002000028000008020004021ac70010000031640000000020c028e5605001000000022800c000000029025af700100000002400000000002210212c3001000000000810000002c608c2d2d400100000000011000000241040248d50010000000000000008020181800216001c004010c140000000206a182123a000c002500a280040000204242252a8000c000100228004000020166c2122f0008404033e04004000020e20ca137a000800203182000400002068002deee0008000012a600000000326a0b6322a000800000022800001802072c600aff00080000002400000000200280012930008000000020000100000421a65adc0008000000000404000000029020ccb000e804000324000100020622621a010006500802620000000000428025ed4000600480aa20200000004428025e840006000202a242000000202624a1e05000600000022800000010042982121300060000002100000000004090352540007800401a080000000007a9a252d000054500002980000000207280252aa00050104056088000000007a8a0428000050001016188000000203a082122a00050000002080000000402202042d700050000002000000000202208252d400050000002100000000203208272a80005000000004000000020620205c94000584400300000000002022082428f0004844003600000000020220025a800004804000e00000010020020235a810004d100030100000000207afc21a000004510003a000000000207280212000004410000e000080000207280202020004410000004000008020200025efc0004005222e3200400002062c021100000400113161e0000000203200212000004001013a26000000020020025a80000400100362a0000000004280212000004001001e2a0000000202200212000004001000e1a0000000203a082120000040010006360000000200200a1e04000400100022e002000020620021200000400100020a0000010202000042800004000202a20400000020662c87a0f0004000200a204000000206a2c23a0a000400010160900000000076002522d000400010060900000002024082562f00040000216140000000203a0821a000004000012a140000000203200a1e040004000003e280000000206280252800004000000c1400040202022042120c0004000000a28000408000322c20e4700040000008000000080206288e5e550004000000e2800400002062c021b5100040000004000040020205008319260004000000400000000020320a25aaa0004000000230000008020501c34ed500040000002200000000000020a4ac7000400000021c000000020520c24adc000400000020800400003052480322b0004000000020000000000220035a870004000000012402000020739c23a9f000400000001040000003078a882a9700040000000100000000203eac24adf00040000000100000000203a9c23abf000400000001000000002033bc25a0c0004000000008000000021720c21a87000400000000e000001020728025bd100040000000050000000100608248f700040000000040000000204208a1e850004000000004000000000428021e9c0004000000004000000000200c25bfc000400000000600200020072d821ebf00040000000020040012285a4815bd00004000000000004008020300c219470004000000000000000140200c2102c0004000000000000000024760c258df0004000000000000000020721c353d40004000000000000000020300c25ad10004000000000000000020200435bd70004000000000000000004628821a0c0004000000000000000000708025bdc00040000000000000000002a8a25a9a0004000000000000000000200a25a970004000000000000000000129225a9600020000022000000000000250256040002000000e20000000020022001ac20002000000600000000020201821ac7000200000006801400000042d0212510002000000008800000030020821213000200000000000000006022082021700020000000000000000004288a16040003000001200000000020620039b5500010000016080000000002a4821220000100000060800000000032c02328100010000002000000000002208a021700010000000600000080000000a028300010000000082000200202200058d400010000000000000001202a00212870001000000000000000030201aa52870001910003a0800000002020080428c0000884000228000000020620821a0100008c0000228000000000428025280000082400024c000000020220021a8300008002002280000100206a0c142000000800010004000000020420021a000000800003a00000000020821021380000080000120000000000043c0043800000800000260000020020020a25a82000080000020200000002012340428b0000800000000000010020400c21a8700008000000000000000204084258a20000e100002200000000202000a5a06000060000022800000002020002568400005440036200000000004280252800000430000270000000020328021203000040010022800800000040002560c0000400020010000000020320024200000040000320000000002040002d3d0000040000360000000002043823d3d000004000002480100000207280212050000400000202000000000428021a3f000040000000000000802030a02101d000040000000000000000030822508e0000300000a280000000200000252800000340000a280000000006b802528200000c000062800000002062802130000000a0a0062c000000020228023f01000002050025801000002022242162d000002000026800c02002022382122a000002000022800400000002302122300000200002080000180202220212300000020000248000008020003000231000002000006800040a000323021a3200000200000280000000000050002530000020000020000008000022421e650000020000028004000020022001a2e0000020000008000000000202c2162d000002000000000400800000402024300000200000000000000200010202130000010060a0000800000060a8bcb55000001002025c0000000600280246f70000010000014000021000020824adf0000008000a180000000201058212320000008000028000000220023c21e840000004090600000010020525a05ba600000040102740000001204adc202b70000004000004002010020424400a9f0000002000624000000020203020c5d0000002000008000008220300021efd00000038002200000000006888212800000001c00208000000020408005280000000162263000000002000002528000000010302140000000208000293500000001003c00000000020024021ac00000001000a300004000200220212000000001000838000000220021021000000000100060c000002020220021220000000100042c0000002202000212100000001000630000000120220c21a0100000010002380040000000218077800000001000228001800220003c21a000000001000228000004a20100020efc000000100022c000000060000020a8d000000100020c000008000428000adc000000100020a0020012202208252d00000001000202002001220423c21a050000001000200000001220100020abf0000001000228004000200025c25a92000000100002a00200a2007090213580000001000002000401220220c25a900000001a004040000000202200a1e050000000a00004000000020020021a40000000080022800400000040d00120000000005004100000000203a082122a00000004002280000080000200042d00000000222e380040000202210012000000000200a2c000000020024021a800000000200c20000010220023021b2a00000002006280000000202280213800000000200220000000020029823eca0000000200028000010020102c24af700000002000200040000203bfc253d00000000200028004000020600025ad50000000200000004000228001001ec80000000200000000000220001021a800000000111e0c008000000312021a150000000100e20000000020000021ac0000000010061800000802032002121800000001006280000002203000212a800000001002280000000200000216c50000000100228008000000425021afc0000000100028000000020527e25aff0000000100008000008020301021ffc0000000100000000008220100061afc00000001800000000002001212252d400000000600400040080007018b921a0000000020010000002120020ca922200000000200000000001000200258820000000030040004008020028609a850000000010014000001020320025bfc00000000100000000000703000002050000000010000000000040408021a800000000002a00000000020821021a800000000002a00000000020029025e800000000003600000000020220829b5000000000016000000000002a8029378000000000120000000002060802d3d00000000001e00000000020328025e840000000000c24004000022223021a800000000000a20000000020022021e6500000000008080000082223218043d00000000000800000000222524821a000000000000e08000000220024065e64000000000063c000000020329029b50000000000043c000000220325021a1000000000004180000080203a202323a0000000000400000008228580903f8c0000000000400000000220200125ecc00000000004000000000203c4025aed0000000000400000000000268825f6f0000000000668000000000088401ef7000000000026800000002066fc236ff0000000000268000000026662427228000000000024810000002060a465685000000000024000010012002042428500000000002400000000786a082020a00000000002400000000304a0b2222b00000000002400000000200020e46070000000000238400000000025c2124a000000000022800c000020221021203000000000022800400000042902528000000000002280040080200000200c300000000002280000000206230012720000000000228000000000000a0045000000000002284000000202200226c60000000000220004000020025c04a900000000000220004000020001023adf000000000022000400000042542179700000000002200040002010054003970000000000220000000120421a25aae000000000022000000002032d421e570000000000220000000020029820aca0000000000220000000002028c23f2a0000000000220000000000023021a400000000000238000000020520c23f970000000000214002c03820220c2120c0000000000211000002020220c2322c0000000000210000000220521c23f8000000000002100000000243600e722d000000000021000000000002842caff000000000020c000000000260824adf00000000002090000000000a48212c5000000000020800001802022002121300000000002080000080200040212950000000000208000008000429404af70000000000208000008000020224ad00000000000208000008000000021fff00000000002080000002200000102d0000000000020800000006460a8ad21500000000002080000000203b0423ad700000000002080000000201244212d500000000002080000000006c402568500000000002080000000002a20612f500000000002080000000000800242d0000000000020c400000024222461246000000000020400040022020046025c0000000000204000000220220024adc0000000000204000000038d2d423abf0000000000204000000000000021fff00000000002020020002004250212a800000000002020020002004010252840000000000202000001220622a140d000000000002020000012004080042d0000000000020200000022042d01429000000000002030400002000a40252800000000000201000008000000020fd700000000002008000000003088210000000000000200c04000020221c24e970000000000200404080020021800ed20000000000200600000020008001ec40000000000200140008028000164217000000000020005000002012c00528500000000002000140800200030242d30000000000200004000120420c2d6030000000000200004000020401c24091000000000020000200020142102138800000000002000020002005200252940000000000200002000000025c25e8100000000002000005000226018e560f0000000000200000080000228020aca0000000000200000020000020a002a00000000000200000010020420c21b9f000000000020000000806040002ca9f00000000002000000080202008648570000000000200000008000021420797000000000020000000322062083529800000000002000000012205000143d00000000000200000001020620000ade0000000000200000000220c09c2d215000000000020000000022040003c89e0000000000200000000220100c252910000000000200000000220101824abd0000000000200000000220000c25e80000000000020000000022080082821f0000000000200000000200c01026a08000000000020000000020040101c2d0000000000020000000022400102d29e00000000002000000000220238212000000000000200000000020580c349970000000000200000000020427c21a010000000000200000000020400405bb0000000000020000000002032821429000000000002000000000202200353d40000000000200000000020180a23acb0000000000200000000020020403792000000000020000000002000482dfdf00000000002000000000044010293d50000000000200000000001435021a200000000000200000000000c28205bc0000000000020000000000043802cbdc000000000020000000000040802dbd0000000000020000000000040d029f54000000000020000000000063520c2d000000000002000000000002018402d600000000002000000000000ac0097d00000000000200000000000024821add0000000000200000000000028620bd700000000002000000000000020153f00000000000200000000000001224afc0000000000200000000000000c037c4000000000026800000822000520205200000000000580040002203c08e525f0000000000040004008020701c28817000000000004000400800010002d8970000000000040004000022520ca564f00000000000400040000001000248d70000000000040000008030284424adf0000000000040000008000105400a170000000000040000000024460867faf00000000000400000000206d2067e8f0000000000040000000020104000a5f00000000000400000000040040402d70000000000040000000000000024ad7000000000003c010000000367c21eff0000000000028000028220211e04af70000000000028000008220411802bbe0000000000028000008220593c001f2000000000002800000802058d8033720000000000028000000060527c042d200000000000280000000206252840d6000000000002800000000040da252d00000000000028000000000333401bb7000000000002800000000012b2248d7000000000002800000000000b021edf000000000002300000a200435025e6500000000000206040100000004016d00000000000020200000024521c04204000000000002020000002026a4016800000000000020088100002023061a2700000000000200040480200204052b100000000000200040080200024016110000000000020004008000408401a11000000000002000400020058d005a920000000000020004000000021c6589200000000000200000102202adc102b10000000000020000010020028031aae00000000000200000082201194029b7000000000002000000800040d004ad10000000000020000008000001801bd7000000000002000000a020022821aa500000000000200000002284a3c21a0000000000000200000002207bfc21a1000000000000200000002203bbc2121000000000000200000002202abc23a100000000000020000000220425821218000000000002000000020041d005a90000000000002000000020003fc232100000000000020000000200035005a90000000000002000000020002fc25a900000000000020000000200027c25ad0000000000002000000020001f0012900000000000020000000200003103ff70000000000020000000280000021280000000000002000000006002100021600000000000200000000205afc20adf0000000000020000000020422821a970000000000020000000020501922f9f0000000000020000000020027c21ac900000000000200000000205000a1a7500000000000200000000001280016460000000000020000000000027021ae90000000000020000000000022001aa7000000000002000000000000fc017b70000000000020000000000005025fb700000000000200000000000018244c300000000000340000000203204a5e0f00000000000140000000203a08a1e0f0000000000010600001200002825fdf0000000000010000000020663821a580000000000010000000000228401bbf000000000000e0004002202a24073df000000000000980800800008400129800000000000088000000006002212a80000000000008c04000020580826a36000000000000812020802820b9222020000000000008008000221349d216f7000000000000800c020000200025ed500000000000080040182001124043510000000000008004008200110020f9f00000000000080040002000194217f7000000000000800400020042e224ed50000000000008004000000002024fff00000000000080004100203220216350000000000008000008200101802cf300000000000080000080205c1803eb700000000000080000080003092042d4000000000000800000800008002027a00000000000080000084000040012940000000000008000000220300063bbc00000000000080000002007090013d000000000000080000002005080043d000000000000080000002002240003fc00000000000080000002002010047fc0000000000008000000200200025ffc00000000000080000002001038202f30000000000008000000200001024afc000000000000800000010000082021100000000000080000000207a2c208bf0000000000008000000020340924fdf0000000000008000000020021827ebf0000000000008000000020408005bd200000000000080000000003c1c20aff0000000000008000000000301465e3500000000000080000000002488248f70000000000008000000000234400af7000000000000800000000020a800afd00000000000080000000002080002b20000000000008000000000188821a9f00000000000080000000000800252a80000000000008000000000004824ab70000000000008000000000000824afc000000000000d0000000203c98013ff0000000000004a02000220708801ab700000000000040000000202206258b50000000000004000000020222025fff0000000000006000000020628435bf70000000000002000000020760435af2000000000000200000002032b8252d50000000000002000000000400021a0c0000000000001000008000220061fff0000000000001000000000284025acc000000000000080000800000b021fff000000000000080000000061900428f00000000000008000000007082232280000000000000800000000218e21e8f0000000000000404000020021821ad700000000000004000000202010016c400000000000006040000203bbc1439a00000000000002040000203bbc03bb70000000000000200000024000425bb70000000000000200000000220c0128f0000000000000200000000020c051d30000000000000100008028404127ad700000000000000980080000040212540000000000000008018020282021f9500000000000000080080002002002980000000000000008000400202064cc400000000000000080000002c1065ec4000000000000000800000020200027a000000000000000800000006800125600000000000000080000000080202820000000000000008000000008000236000000000000000c020200000420a770000000000000004018020002021f0f0000000000000004010004029023f100000000000000004018220382c052500000000000000004008220380823e0f00000000000000040082202042042c0000000000000000400820070c82124a0000000000000004008220024021e2d000000000000000400802040c2240d30000000000000004008100000009ac2000000000000000400002242bc217dc000000000000000400002042d0237540000000000000004000000601025659000000000000000400000002d023f6a0000000000000004000000024801e150000000000000006000200422421a160000000000000002000000528001aad00000000000000024000000030152d000000000000000006080000000212d00000000000000000108022400264edf00000000000000000b0000001c0004000000000000000000100a00040033200000000000000000010020680003b2a0000000000000000010020228023f140000000000000000010000624421a970000000000000000010000029c000810000000000000000010000028c05b55000000000000000001000000d0053350000000000000000010000002c01a910000000000000000008240107408a5700000000000000000080283b0c21eff00000000000000000080202050012170000000000000000008020200a25ffc000000000000000000802002192069f0000000000000000008020000125e9f00000000000000000080007d2a25e1f00000000000000000080003d1023fdf00000000000000000080002850402560000000000000000008000020861aa70000000000000000008000000061aaf000000000000000000c200038003be70000000000000000006000140001eac00000000000000000012203280142900000000000000000001a0002c00439000000000000000000008001a0800a0c00000000000000000006224024275c100000000000000000002204040063d8000000000000000000022022a80339000000000000000000002202040043fc0000000000000000000220080025e9e0000000000000000000220000023a980000000000000000000220000021acc0000000000000000000209022801ad000000000000000000002007210050c40000000000000000000200425025a44000000000000000000020040c005ad000000000000000000002007020412bc0000000000000000000200227421a7f0000000000000000000200021025ac000000000000000000001800040812620000000000000000000032400420e9f0000000000000000000022e09024ef700000000000000000000205e0c26af70000000000000000000020434825a9f000000000000000000002040a825a850000000000000000000020401827fd70000000000000000000020400425bdf00000000000000000000203000e5e440000000000000000000020381025ffc000000000000000000002024506165600000000000000000000202032056f10000000000000000000020201064efc00000000000000000000200a812deff00000000000000000000200aa425f9f00000000000000000000200294817d70000000000000000000020005103fe20000000000000000000024409021fdf0000000000000000000004208401adf0000000000000000000006001060cdd000000000000000000000073a20428700000000000000000000007188040db000000000000000000000042d021b900000000000000000000000429a04ad50000000000000000000000404a193d00000000000000000000000404021b94000000000000000000000071942589f00000000000000000000003182040d000000000000000000000002e0825adf00000000000000000000002ca0256730000000000000000000000228661adf0000000000000000000000228c20abf000000000000000000000020ac01ef70000000000000000000000201c0185400000000000000000000002019258660000000000000000000000200821ebf0000000000000000000000128085a8f000000000000000000000010840129b00000000000000000000000d48230d700000000000000000000000ab0032ba000000000000000000000002e064edf0000000000000000000000023825bbf0000000000000000000000021003f3e000000000000000000000000e204be00000000000000000000000009402716000000000000000000000000c805d2b0000000000000000000000003401bc20000000000000000000000003404ed1000000000000000000000000340127300000000000000000000000015209070000000000000000000000000e10c000000000000000000000000000000000 124 (unpackF 0x3f84e1462262c085f57d52000001d93be980dd8a15400b090f0009c26c000dd421c176b6400002610013f068f76322a1be7b5d502149d20614900000001cc638f0264005a88c6040019c0031618aa4220c8036f4001be50705e50005aa6c00940000ed2800000000a21c0f958c3b158127dc6f4604e31c5a5640100000001fc7b40b0946f955bda04f56d012b1cc48f8001bd13005d35617c03ab1252d897115018000003e13c00abcc0a6221791990002d00095000b94fc5a0498e006bf410dc002980b00057c9c27d70a640057c7598800028c89eca32705c7b5278b8a64e24c2958430d00042ba37d8b0391f0004f6ada95247e70632156d27b48e000d7ac0c87a67238c00001b20115d44948a7d7c0013231cd642c7e772ba4316448400000e30014952c03424ff31d0f7c5c14a9b31092f2192413c007198351a549c47c87e510c1ec4f4ee0081b0aa4562812001494b400adc9c01a611be874a82161986394a5670e887d43491627cc5c000754b1856647e08ac2b3d965751b64d8e4786f1c0000ad471bd2e461c1000ff170000008827000584008a2a0aceb29a5c585c704f4d47f11aa6972ac5de1bd2a1c257acc910010c94c701d400001e67dc004f092001bc00252242a5002988ec0001400454eb200001bd3f1780060e3b2fabc5501b270006f06f8ec002415e7f07a76c8c114340006fa9c7510eac2cc003f502490e31b8750c4178c1188c8691182a3349c1bcfd1bcb0049650021800055adc003d49000226af0c13c0130011d5ee7d000006b1611fd53000d17047e000756e40099c2d1c9eb078003180083dea000c90007063055490001c29c1beb13f6692bcf00027f5286f0017fb489c8c2d42f0b900000000d058475002380003e33522002b10018c47400a00001be2d0de240025d55561028005ce7d0004fb81c18dc030f00098061969380004527c005f5c1002d10004f03c75000004b4004912469675b68c8178e352000a899b0000000204000003442e21800948001ee33169c9000f92385aa25315290438c9c9161d248830841200277270002f05c4dc003ec756f0aa0007914eb30000b001a12ea1c46d0263235219328d94a002ac156ce18800001162b95756dd73385d20400298e932a5a0014a271a410c002ccdb04a1e5cc709c89c618a6239ef0c80052c0e1c29c00162000d60024e000e27f06f1657c109450017d58d03514c87c06f4b4005cc7070c00002de000034fcdc7055f1be4b00147848002f4421a0354052a00191248000020c0b19f00000352986ac757206a039bc0006928c6fb12cd0006f1e800628524aca2271d500064320002958a681163601a9e84d6b40166c004a8004a8be928000009d32097076080065a181f50024e2005da694500cfd0a0005293454c004fd4500c755c40029400000a144c370022f24d508885328c024fc00548422700062c9c490390009f6fdbda4000271061c4e12907044eb03c0a600086a743f3d400298941729b001600001d10a289c400b5c0091d4692c009c4001092a002b00ac001d475ac0b2ac00416a1c00070754086bc49958209080140c0f3889ea01ed0009eb5800002241bcb493068992380000006c7e51800408c89040ea604400198000f84558000286006961bc5da62a6ab96e770007b0001449c0040038800a944f31d51a71210013f0029c1c1560018a7043d6b52010c276b4955b82c01400000bb0dc00102aa00132001290012627100276009f000294380606f519a5000e8000b8280f0679530709c164760029c6d0e200202a6280a8e08a047008e920057b0d000a4c8e394e20002f72c00ac00e7019fa8c00078754d46f00034299da5dc00275130004c32033000000680032d53211bd174001243a3c15d0007217274058923f45d298866f824218001f0c7a115d03978321e70f0b55156893d73175361685239000660c8a7c001ac00a980042418218000f13b0021b4929c3ca0e000006dc9c7b0020008f8c5a24206f5ce6376a136f004b7800000009795c2998f21c00000707f00000001a028459c8d000425749c000000007500400892d10009c2117853c003891a0a0002709c7cde11700004a39000c49b8993f8707f08640e320005f1f86f04a291bc003b9aa860e0a88521ca506ec0035870528343d9aa00015288700001800194130bf4d80023db7528c0502b028875002a482a87335831c23c39a6e8ac551c0126f0753c07e6c43400111001a66387000034b7d0c69227319785b49c342961bc36796620d14f161a22e4000389a37c011115251c9c11d250009c14ce24bc00aa401ad4230025074418ad9ba2b810ab4b857c6fa89bc7089d1bc3d7a92a1b80032000526071ca3b0014a79cdb000e3b300010055639111bc000009c000cd44cc80009c4c800418a639d33161fca8a87000007b800000001e0b500dea2c53fb00545f87a00173ac0004fe4d0003eb4070655170005d12248000f21141221c6206e0115cc857c5a690001c25a000000029f79df45145c1e58b2909c0a0000012908118a60ca1bc000000041d821bd31995dca6d1d1bd6021ec61e46f001320cddf91d7c3940800a5a001087f91b06e0b844120ae8c62003000001ed10ac197001e527278271de10c94608116a69905dad4d8093444da728c251cbad67c2189f001a01d511385e240c9c0486f3b5329053380400000b3002b1641335bd5300111a680d1c00e45c9a270002722c5ad15615ea72490000c74d03a18055125020006f0000924c00808001c0a641c5db0908886c8ac17c8cc670ecdb65c024909c1beb1adc00002741c01700070001ac1bc007e0430644c30c60001e740d8916d8e0000033560000ac0e400ac1763a4001bd581c1a650dcd04987000774c85f2fc003f54b896af4206540c709ac000006f000700d69800284030007315429800000aa6f5b93846f001d16f1422394bb0a2e244006f5fa7700e0004ea5c003c1590b4f5005dd050bf0456f001a348c0028c1200000419061487e7e4006c85c6240068e9824eae00dbca3dac1c0a7840000f800a6cd0169010006fa8e7f190000d9780a1461de6a0015d3f40000277a21102ac534be5d968924f8be64800a728c65ac7272c49548640400074001bed36f08b534e10007a3fcbc002c700005af4007dc00ac1b686400459324bc0000086001e2b545e35a81ae8004548e66c5b559935840083a4750a6d002a0a3ad2ac000000757f17a0013f1c011ac278a28c6294b5748128bcfd074c888a8f2326f001ca422d00d87000000172704e0920004420812b71611bc8645c9c0005a00870002b1002581d522520009c1d8aa9080011d26c2904a1c30434170be8f9490006fa48fd71078272980397001cab168720009f70635554a3219185d6986263d62c208150e1bd3a19932b025016a8c0006fa726eb82271fa9d000006f04b2520529a1b1c2c0002968acbfac0657f441148122c13f050f0154001d6088b0003dc5e81c91a904d5be58245506325e299120f6af1784a2522b8355d000003790274170a7ad334853288821d4f46cdf91551b4f8f711c6f1bd8d51400000003913ab04e2149e6b0470218183c8005749c0ecd7ab424519bc8345e0028d678d927173410126683d0007a1bc70304d861d4939698000ce7a5450392432ecc79cd59145c100757f000a1400314752953258529ac07e0006f1bd38a61a71c1d927c700008687dec64180002192e4005f8e597c006250f052031c149260bf074000008e6f0f09928e00118a5c8e589fb1c04a4f0004bde500126775631c2914086faf8a200000000adb39f912c5a00000910c97dea3710cd5c4008da8a3b46f4c93f171b0000125b49f6f12665202b62c203a985900044470951db9a8ed5f49857227b789ca786f0016bb6cc089532320cd268000d87f0dd177525cb10000093f6d52b1c10f11c027fd989600021800584750007511c9f0001270da00026e8ded61bd94380fc0e54a008fd844754681c0ee845286a0041856d2f001ce6f2bb1b1e52849f7dc431c23c1c08eaa01b6ae2a0000063870afcfe5b245a7081042173c5605144b8ee7e94070b1c7e001cd0000082e661549cae40069d039e8370025c000790cc70000005f9e85800042a5a3f86f23800246863d006976891bdbd7f0d44fd76294005865686596000000381e27400921415f60045e1c0010e6fd098bd8e54c004649c3c0cb70682279c1000dd5d2597b08b0003b0068d568a5001128190c25d453424a0023d6d8e51bc6f5718e292b0254be001bd462079d4438146f27cd421a5d3764a000847300027ab54fc0087aa67063429a7aa9ca52cdfd34400704a5015a9279923213f1bc3e0002b0006f0010e5b59d7047032000195283badd0005a2a4700e5a45488d61c461687000120060bc0056c36000001bd178004706f16871048008f1fa01400001b9ac20d0a8007b22347ab80484008005520004bc6f000000289c94e79001568b67b7787700a633f96dab00624c001bcf50017c002360029e1687a1a401070001d4540406f45d036440e2146f680001f8de1485a14a406f103121d0b1c12ac000155bc4e06f514876680000a767fc00651cf6f4004fc6f2f2735600222000af80000117000911bc705259f189367d53600283780006c4024cdb22acfa6f18c31ca52dc0132cfd0edc20000daa27a0ddbf788b80027b51800b2c00898357f010254c883c704925c4fc010ec0038e84b2cf0201d64e6c600055002432c8c10dc00318b5001d10002e230005408eae49fa725a13c008b855432b9a2c75185d0a31f4324000022ead9db0d000004006b5bd00266218125f0b70ce45062d50000f000f203ac321990001847c9034f000000009b8a0008896222d8e86f1ea110006f288000d028001e02a255040701bc700ace3a9c7063874414001bdd6000001c0752181200153001061a9360e5614c8000ec393a9991c0a74fc91000c30000036a97648000026b11146a6092001bd1c9bc2957e8c400430008886f4613f0009c20c002704d17000961351bec986a23704120005dada54b28a30f9698f40000187000ea6f21e855e8122a26f1c11bc0f56a50ab86a01800549534ec00b700000070002b003cf20000a595bb002b051d791bd91176b096a450614c40c341c0004342c001ef44d6e00068039a4b1463aad663bccd6680000070918004c80004802460006f177001e36a01893400a64555692300000000002466e4646132000ab285000a748932002651c0759790c6f1c11bdf6002880f0033d800458640f412595bc10c006520aa843b52976000d7002bd6f20485e0c8eec14905e704002053676d955c9940009c0790363a031bcc817d92000041bc2b9f8db604027f000002b2ad000340b93c0000cec0000975145a00000002b016800001dc000007b15f8da51011f00012c534419b95e566027cc003c10b15e8796a98780fe7667e148004d87a5247536a18211ec49400168006687362cd1001119cc0e244001ec001d6a45ee401a1043e05a8e67798c0d0a0de1b121a613d4e2c02fcff09c1800120895154fed60000053000430758adcd514703200007a6e4aa9057d57000e2ac05a0046256c704009c760c515400244760000200074000fc42ab433cfd58c00590019f65a2700e685130000014cf01686fb5848000e51be55598d0532286806a218e5000a31c13f3fcf0154fdac000475ed000010006f0dcf20057e32c3c271ac148ca1c8c7b7e35418000dec300ad90006f1c403320a57b8961690b8400046075001bd2402225194246a86bc003cd49508729408606a3c0023f28400a0cc20000045a6e4be150009b270391687527cbc479172986f000595508624000001fc27e9535000129a68c53fa24006aa5a9edba222b00dd3308503638001be138780022a04048d290cf73c69b4fcec7ec75008006f1300029a2b0a75fad14fc0000000968000746254e68000440024f00089a4c6f001e5000003328b000001d52a001176acc806000169fc941bcaa800304366cc0071cf09ba6c27c1000996681a51c0a4002d25b470538010ed278948600075902421e8af2703786d4f0006f075371b4000000044c758306f000001bc9e0017a009c38610e2f06f490004406f1c87fa5149208004f09c000683f4008d40036cd32713c6f00058aa704a4ba044f8354600002574c137418108001f800001990007043aa05fc18000000e1454609256800abdcf048000d13b1bc9f00246000860000054c9c7c800015c4000a67a0935001e2b1619659992000006360014710d7e0414500000404600489c1114a4e8d87946f7b29e11000002b0446761686a468e1348010017e1bc12608000448714c0001e941551a6a8700009a0cd2023dd67703496dbc51428b6a4469ed32060c0029c5d8e50019c002ae00c6f1c0000007d454000dc008f0186c87a554221c07ca0c00639a3000d00029b0000031c0e002c89454686cfd51400b10021c29c000005357e001e00d086001746509f3c8001bc9f08a7b0006a70cf013c6f6249c6f04f000008840000000b11252087a97cf5b40701be37561670005a00091030111bc132d07e57c0019cf60f0a595c3b63c006a03924c124069ca4c3965000000cd4e400340002700162870a9a9966c3652e1005c60149b7b3c3b82400000860a000a08007c4331be3a4d11f48ac10014a1d9324902e0009c9b9c55547023c9c5101201511109f75682b01c5024a984bc84920564e0e720c001c202000fe3445a850000d13f299065182110c1865e2710d0310e20090aa2182380a5f002c755403b1265008019b9cc528000006d048eba62029b4004615d4610a1f17e6b4001bcf10000080800098403c51e000001346a0001200106000b64fc7054170961c14cc379ed5f2d0251bc40740480009c3c61d0014f404000003457a642d4cd009cd0680059800209d93519c7f8299b875b34a6240d94d9be2f4043c1692718b71aad000000d23432a7b00000ac0402d46805566925682d8040aeb7584467012c07c630452f0003f060c0001731a6ab5897950102ac047769131c09f0ed74b2a5e0014b36470000301bc861c9325d6a7804001c1052e870ab80010800338d0492162991b8fc000006992c700014836c0086649001d92add41558195c971bcba85c3415df000090916bb8510444e9aa622331c8e001341c1430018e67800000009641f0d2a512000b6d113c800120001d4341c0a749000000c7814434fe3ba616c2b8ad000f000c001bc008c4705451744000612420000082d4f4a4000692ab5edc454862fdf41fc6f29c9c0f6c5208180002b0e91500280a0c921b9fa6aa001d506aba48a5c10880e5271c31bdbc000121bc5096c33001785165c20800164491bc06000af36e421d4864f0675f43353428619d01020327a0633ec901400358fb86d4a168002c23d5dd8f2f09c24cc13f5c11c1c1560fd89070294006e8f0270704c870000fdac027a6000001c53a86f16d9821415321b80cd496fe68a725829c95335f81080004496270c00000d002749bca71bc00ac94570c00000156cd2aa85113846a2620b7f06394a5a10800851cf8f860188701c000ad94b1bd18ae2569940049075624f02751d000584d055868a6b69b70010021ab00261e58c0086070ac62f796be15400a44181541270d4bac0741bec2000e324d45000c86ba0e968001be7014ca98d0f074dfc63d250006f212d0000fd32070000907b11c00121048199583b011140007080a6700186000a6048b43e80200252004004f4c8340fd5c92a4e29c561e46040029256000000d07528e7100000b749d5f54d000000015d6f21d002bb04911001ce2414a604dd194b517ceb000f000000000001d0001bcec001bc2f0352c61d2e813320723f4016f0005f86750298720a1474001c2260005a000c73f55b0000078c8277c002182b84c6f000921d4004b80006053704005552970c3657400001ba19944001d51a0000090e2d6ad218c84c470000f3049130386d9f842a60e12e8e2511c7002b23e000320c1019d0b3c0000070af07521ab828475000d3565bc0012b1d5580018903a6089dde57db41c1c32124901d324fc001ccdd00132341a401cf20020d6e06f0543762400619490b000891743d4e30b870ae1811bc001c000002090b9ed0e5490006f838bc1300070434205483dcfe25e991bc008416045da98ddeba6000000701415f7a06f001bc4857e001b500008000003cac4300835fed4ab4496f186008cd5f809020d51d4011eab6001f6785b06f2ad0e9e1018864c8c82ae76000e0000007ddbdad26c7521705a6eb08003995d004c70003c14800000ae0006e6f44044c00271240009e7b173098720025700000436570cde74c1ae002da1e8489e4008bc0010a121c25b0ad11418006f010afc00000c34a0005e09c81d134551a8f4b4a54c21015f6f48f15412 10 j)
def qyQ (j : Nat) : Bool := dagCheckNodeF (m 723) (g 723) (hintBounds qyM (qyP j)) 4828 (dagTraceF (m 723) (s 723) 10 qyN) qyO j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qyR : ∀ j, 0 ≤ j → j < 4828 → qyQ j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qyS : cert 723 :=
  lowerFull (kc qc1 (kc qc2 (kc qdp (kc qdw (kc qdx (kc qdy (kc qdF (kc qdG (kc qdH (kc qdO (kc qdP (kc qdQ (kc qdR (kc qdS (kc qdT (kc qd0 (kc qd1 (kc qd2 (kc qd3 (kc qd4 (kc qju (kc qqH (kc qd5 (kc qef (kc qeg (kc qeh (kc qei (kc qej (kc qek (kc qel (kc qfU (kc qem (kc qen (kc qeo (kc qep (kc qm1 (kc qie (kc qnI (kc qnJ (kc qpT (kc qwW (kc qeq (kc qkF (kc qtZ (kc qwX (kc qm2 (kc qyt (kc qhM (kc qnr (kc qiS (kc qjY (kc qkc (kc qkd (kc qqI (kc qlM (kc qqJ (kc qhU (kc qyu (kc qiT (kc qhV (kc qwY (kc qoB (kc qoM (kc qoC (kc qn3 (kc qyv (kc qoN (kc qyw (kc qs2 (kc qkm (kc qmi (kc qyx (kc qrQ (kc qm3 (kc qeY (kc qeZ (kc qe0 (kc qe1 (kc qo0 (kc qvy (kc qxA (kc qfd (kc qfp (kc qfq (kc qgd (kc qge (kc qgm (kc qgn (kc qrm (kc qp2 (kc qyy (kc qp3 (kc qp1 (kc qp4 (kc qyz (kc qtb (kc qsm (kc qjB (kc qjC (kc qjD (kc qjE (kc qyA (kc qyB (kc qj7 (kc qw3 (kc qj9 (kc qkt (kc qku (kc qxc (kc qmp (kc qna (kc qyJ (kc qyI (kc qyi (kc qyK (kc qti (kc qxO (kc qyL (kc qrh (kc qq2 (kc qrw (kc qrt (kc qr1 (kc qrX (kb0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qyR

theorem qyT : cert 724 :=
  lowerAlias qbM (by decide +kernel) qyS
theorem qyU : cert 725 :=
  lowerAlias qcN (by decide +kernel) qyS
def qyV : List (Nat × List Nat × Nat × Nat) := [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16, e 17, e 18, e 19, e 20, e 21, e 22, e 23, e 24, e 25, e 26, e 27, e 28, e 29, e 30, e 31, e 32, e 33, e 34, e 35, e 36, e 37, e 38, e 39, e 40, e 41, e 42, e 43, e 44, e 45, e 46, e 47, e 48, e 49, e 50, e 51, e 52, e 53, e 54, e 55, e 56, e 57, e 58, e 59, e 60, e 61, e 62, e 63, e 64, e 65, e 66, e 67, e 68, e 69, e 70, e 71, e 72, e 73, e 74, e 75, e 76, e 77, e 78, e 79, e 80, e 81, e 82, e 83, e 84, e 85, e 86, e 87, e 88, e 89, e 90, e 91, e 92, e 93, e 94, e 95, e 96, e 97, e 98, e 99, e 100, e 101, e 102, e 103, e 104, e 105, e 106, e 107, e 108, e 109, e 111, e 112, e 113, e 114, e 115, e 116, e 117, e 118, e 119, e 120, e 121, e 122, e 124, e 125, e 126, e 127, e 128, e 129, e 130, e 131, e 132, e 133, e 134, e 135, e 136, e 137, e 138, e 139, e 140, e 141, e 142, e 143, e 144, e 145, e 146, e 147, e 148, e 149, e 150, e 151, e 152, e 153, e 154, e 155, e 156, e 157, e 158, e 159, e 160, e 161, e 162, e 163, e 164, e 165, e 167, e 168, e 169, e 170, e 171, e 172, e 175, e 176, e 177, e 178, e 179, e 180, e 181, e 182, e 183, e 184, e 185, e 186, e 187, e 188, e 189, e 190, e 195, e 196, e 197, e 198, e 199, e 200, e 201, e 202, e 203, e 204, e 205, e 206, e 209, e 210, e 211, e 212, e 213, e 214, e 215, e 216, e 217, e 218, e 219, e 220, e 221, e 222, e 223, e 224, e 225, e 226, e 227, e 228, e 229, e 230, e 231, e 232, e 208, e 233, e 234, e 237, e 238, e 239, e 240, e 241, e 242, e 243, e 244, e 245, e 246, e 247, e 248, e 249, e 250, e 251, e 252, e 253, e 254, e 256, e 257, e 258, e 259, e 260, e 261, e 264, e 265, e 266, e 269, e 270, e 271, e 272, e 273, e 274, e 280, e 281, e 282, e 283, e 284, e 285, e 291, e 292, e 293, e 294, e 295, e 296, e 297, e 298, e 299, e 300, e 301, e 302, e 303, e 304, e 305, e 307, e 308, e 309, e 310, e 311, e 312, e 313, e 314, e 315, e 316, e 317, e 318, e 319, e 320, e 321, e 322, e 323, e 324, e 325, e 326, e 327, e 328, e 329, e 330, e 331, e 332, e 333, e 334, e 335, e 336, e 339, e 340, e 341, e 342, e 343, e 344, e 345, e 346, e 347, e 348, e 349, e 350, e 351, e 352, e 353, e 355, e 356, e 359, e 360, e 361, e 362, e 363, e 364, e 365, e 366, e 367, e 368, e 369, e 370, e 371, e 372, e 373, e 374, e 375, e 376, e 377, e 354, e 378, e 379, e 380, e 381, e 382, e 383, e 384, e 386, e 387, e 388, e 389, e 394, e 395, e 396, e 393, e 397, e 398, e 399, e 400, e 401, e 402, e 403, e 408, e 407, e 409, e 410, e 411, e 412, e 385, e 413, e 414, e 421, e 422, e 423, e 426, e 427, e 425, e 428, e 429, e 430, e 436, e 437, e 438, e 435, e 443, e 457, e 458, e 459, e 460, e 461, e 462, e 463, e 464, e 465, e 466, e 442, e 469, e 470, e 456, e 471, e 472, e 473, e 474, e 475, e 476, e 477, e 478, e 479, e 480, e 481, e 482, e 483, e 491, e 492, e 495, e 496, e 497, e 498, e 494, e 499, e 500, e 501, e 502, e 490, e 503, e 505, e 506, e 507, e 508, e 504, e 509, e 513, e 514, e 515, e 516, e 517, e 518, e 520, e 521, e 522, e 527, e 528, e 529, e 526, e 519, e 530, e 531, e 532, e 535, e 536, e 537, e 538, e 542, e 543, e 534, e 544, e 547, e 548, e 541, e 549, e 550, e 551, e 552, e 553, e 554, e 555, e 546, e 561, e 562, e 563, e 565, e 566, e 567, e 564, e 568, e 569, e 583, e 584, e 585, e 586, e 598, e 599, e 603, e 582, e 604, e 605, e 597, e 602, e 618, e 619, e 617, e 642, e 643, e 641, e 672, e 673, e 674, e 697, e 698, e 699, e 696, e 700, e 701, e 708, e 707, e 709, e 723, e 724, e 725]
def qyW : Nat → Nat × Nat := unpackForestF 0x6d92b6b4ae9ce998192aeab05f171b7b285a9a38ae000002163299055400000fc4574d5259ce598c468a7c345000002681b10a4d8000002da3335c56dee0b8f7a5d5222d926590000003235652127a821b00000044947409ab1a8da9b54daa4a641d49a36ad5d0a8bae494f2ccaaa05169d80a8f24576b92d9a695000000835684e23339c5947948a4b2547913783455de448e658342dab517116cb848ed713f37a358c89ec1928e813576b82db9255d126eead94455a2b88a999c54964b46537a37890110936b686a645592f97095d812da8f264471afa04d69488ae00000830220fa510c46de6a35a52137a9097c642b45c0460000003cd92218ca351254aca39ac1d9e92dee14662f0bf3924dc890d6988744aca58969920f8d6ab36b206b436ad6d028c4d715f894aa3df174b126eec465471b585a55c0007e95b475e9b22129700f2aa0000035a3523ad75f94da3245a5582b97019d756c89803452123b7c0d0c02686224b170289705bc526cec19641a933ba8550de6d662347409b7a66dbd380885e96d6589a3dd198b88ae0000055db7800001778d08547f7bab53d2d58a526acd864310b7a38dbc00000354573f41a29d59cc46ba000004f6b30000012b27e6db6b4a02fa049bde74e8f4a6f1d0322ac5a9466cad712b7162ba248d94829e78a6f53ab7bc8dac1a2be22a6e595afbb11560f8be0d2566522d3971559d2549226f0000027e9518e4db044668653641f16d1c6b6f236f1c9aa8b8575ae076ad1344e1bfaac57d066caa0c55000002d759d5606e32c6d6b9a7a5097d778b43536f6b815b40dfc2d2b60000000d2a8000010a6b4a4257730321f09ac896b45c04f164320c45511dad0ac8642e1278dc1b1b56d68e2567912ba505acc0afef737f5211f83451d2fad4f223f68e2db5c17cf626aa98546b81f9a49d9718b6a415a470ab3d4170b128e0000042c322151546a8de6226f6b89d800001adad0f495f0000012edd8000004285400000290dbcde6b64493b4e2b344b1ed07acc44b6f3e1b59709bc892ae8126b131323c893db568e0745606a2b800001ae26ee6457426b51b65ac6e6f6a436b000002831b44e4e9045666b8a783c4d5b5696f245f0000010f9e8968aa8115a611aeb7d59c2d4ae9aa6f22637aac8fd3d0ecda85b0000011252c5b2d6d005c41e3329c198384d6e106774936800001ae296e5c655ce2bb5c13c0000061b6b4722f812d54b808e0d02b408b783517c6a24e6f45b16d220c91a1418bafc86c16cb791212c00000018547e22f8000012dade699556b8a3b5c97c000005916d224ad8e71b5bc28c44c57408abbd4dfcec4c8000006b825bb0ded5648e000004d9b211317c198aeab05636c9fa78d1c524cc75834000003c09b4356d6e906c44e2bb895a1716bed734b069afaf2d50452de000007a0a235cd6c096b29aa6b311a6960d50d40ce1c26f4bcb30d44ac892be642546e41a2564edf00c8000005a932a089b0f14d6bd4567322d9b61ac858aad702f7ba353dcdec452cef225f4ad358180d0386de61b475c62fa5b59c2d2aab8c6b0000010899000000f245b0000005a96def6f4b8b5b2e1b7a82dfcff2a8ebc55770b2148951564ae32c5d49135c40595ae49600000069b52ac0fc000006226b4ac9b9f0d560f6becec6d595a3b3a9dd944ce3225b6b9a3a04559e56fca416f3c5b7a0496c6a4de4015409c9aa68ded1c8de0d257530a2baf1b50a6fef7c6d4ad25bf11bd2f4cd02a5c4a02d83497cbd4d80d0276922e9889460f8de3f45f36c9d80000208088000001662b800001776b4f4c56378a300000128256d724f4962b9a91699d8aa00000108b21ea1512b2d6d735f42a36b5e954646fa0eb546d5aaa56d2c646b43c8444b41a24892c000001446f5383706a9acc36969415f55a2fa56db5ae25e4486f15d2e1ecd90b80de6a27d5e9ab1bcdbc00000999442c4af954d503628873934505bd8ca9b1846cada8577a52f8ae4954b6a8de16473ab429117d9f8ae9415b 10 11
def qyX : Nat → Nat → Option Nat := hashLinksTagF (m 726) (s 726) 12 549 (unpackF 0x184f4ef104000e35a04d0b19d1c088e082a44273edb724c0c8cd3f025653d19b0650a2f0ea552aedb8650f28be5e6010f37414d00ac877f386f889d9bda706fe1ac2abfc02fce2a1e7261d680e018e4e33c06a000704e97afcaec93e7ce6a986e9bea0e3ef1982d68278a0a5c03d10510f0c6c0092bac8ce88f513260f3788daddc50164b50db000d0fa5123c66957afee06368540a788ae00669a2a4c26c09a38204e058f0046710914abd387e0a30441d06e6a70c30c970d7a981850d69fa67a240f173b034e3662b7044982f2e16e3b3dff2550108017aa45f74783f907b061103dc98e9a527015207f479cf02375acc7350e0b0ec60d754f09c39d82223a9240e5e1a6fe60294700e982ce97099cc5569 4) (dagTraceF (m 726) (s 726) 12 qyW)
def qyY (j : Nat) : Nat := sparseHintsF 0x3bdf5f745eecfe5d68dfa7967446be7357ca8fb916ef19e4e1dd9c0fb37b99eec2cdbf65b5f7f66766c072d6c53abb775293e9a6bd1f57a1a933ef1e7427cd649987972b56e4bacc81598db9f1750e2661c3dbd8559b0651e04a0bf64d7cf76f60fde45fbb84374d8ee62e5c12db6bdb6afa2cfb9594abb11615fb9ebaf256ba9ac44d5697ea8f154923a81c34daa69673d24a1a33d74468684d0500e39f0c53bb9a73af4e01d9b13d3447a64904c15f975372c2a252f5c9c27927452279e40d0c75b08d6d3189922c53c4ee788cc50f29e1aaec2d21847cb06c8e099040b2080640fee79f9efbed1b7c458f56c9e6913c3a6777beec999d4d1b9f6972c4ae3881c176b79a56e3beda391b011b562869eb6d1d819e55b33a4657bec87a18dad3132161c28c1e6981a8afe545f326bcc69770a2e75b5c526b72616c28ad09f59824b1b5561292bcd6571a0ac189552c2a41953caea4abd464c282e74f73a9ce81362ea651d4babe95a6d28ca24d51491a4906751cefa33d8459b8899690f4fa166141f3682469010e1fadd3e7b87ad88f32a1dc293a4ce72e6ce20f1bd9a36ac26ba6cd19719c5b32ab863e5cc27597fd42f1b85c770b5ad162e22b83655764a6f0143a9271d64c28495aa92615240304666889ac90c1d20a383f2887a500ef161d2ae38c646e2d8d55c19b3e312905f6b8b7dc1642e2af64528d8a053138a025c54496888e91114242145040c707bd70f01e1cb5436ca869900cb9e187402ee80575a0a42a12f64234a83f5d0742a0d744182b029da04ba007c6c0c4d0119c0173001564000a80000 0x80a01801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9e97a1e7799e5791e3789db7659c66d565413f3ecfa3e602806007f1fb7e9f97e1f77d9f57d1f07bdee769d96699864d925795d5314b4f13a3ecfa3e602806007f1fb7e9f97e1f77d1f07bded7ade879de5785e077ddd769d9509404f9394e1374d9354c5304a52547d1e46919461174490d429083ecfa3e46c1ae02806007f1fb7e9f87ddf57c1ee7b5eb7a1e2785df779dc76dd974db45f9435053d4ed394e1374d5344cd2a4a11f4791d4711b4651845d154390b42909420fb3e8f91b46b80a01801fc7edf97e1f77d5f47c1ed7ade97a1e177ddd76dd9759b35fd394e1374d52047d1e4751c46d194611742d0a425083ecfa3e46b80a01801fc7e9f97e1f77d9f47bded7ade8791e0775db769d46c581509404f9364d1314c12f4b929495224691344911434fb3e8f91b202806007f1fb7e9f97e1f77d9ee7b5eb7a1e3779dc76dda729b05f1435053d4ed344cd314b52c4a92849120459154410e3ecfa3e46d80a01801fb7e9f97e1f77d9f57bdee7b5eb7a1e0779dd771d072db26bd805f543509415013e4f53b4d9344cd314c12f4b92d4b12a4a52849524489204691645513449114410e434fb3e8f91b46c80a017f1fb7e9f77d5f47cdf27c5ec7a9e6791e376dda6799d5a13a49d26430fb3e8f91ae02805fc7edfa7dd5d5314b5093f4f93d4f13a4d1314650d3ecfa324b22488e1cc721b46c1ac631886015c3d09602805fc7e5f87d9f47bddd769d4661785bd68585485013d4f13a4dd364c126468fb3e4cb28c9d1f86d1b06b1a868190601384c128310c202805fc7ddf5769a6509404f93c4e9374d9354d1324c5304bd2e4a928465134450c40cfb3e8f9378dc318962386d1b06b18c6213c4410202805fb7e9f97e1f77d5ee771db741a9671685916250d414fd3e4f53b4e9394e1334c52d4b12b49d2047d16441023e8cf3187f1b46c1ac6a1a46718c4c1144480a017edf87ddf67d1ee76d6e5a16458d414fd3e4ed3a4e12949d25430fb3e8f9378db3249f2446d1b06b19c63188601384a114440c02c80a017e9f97e1f77d5f47cdf27c5ea7a5e7799e5791e3789d8749c7711b76d9b26c1a96a1a66959965d695955954d3f4f1324ad1d45d1443cfb3e8f91b46c80a017e5f87cda546517434f931c9f22c861b46c1a8691a06719063188611805f15c450f43109602801fc7edf97ddf57d1f077dd9759935dd765b569519414f13a4dd354851e464fb3e8cf3248c1e86d1b06b1a4681885f110421002e0b202801fc7edf87ddf67d1f37c9f17b1e979de6795e478de275dce715c36e9b56d1af6b1a7691a2659915a165569584fd3a4bd27495234510c3ecfa3e46d1ae02801fc7e9f77d9f27b9de729a466d6959d635053c4e13349d25480fa2889c2447c1b46c1ac6a1a46819c631884f130451102c80a007edfa7e5f87d9f47cdf27c5ec7a9e9799e276dd96819f5a53c4ad2143cfb3e8f91b202801fb7e9f97e1db6895e5754c52d43509414fd3d4f13b4e9394e1314a92849d1f4550e410fb3e4c71d8751b46c1ac6480a007e9f97ddf57b9db5b16959d625053f4f13b4e1274811f469083e8f932cb427c8e2186d1b06b19c6317c5813045110421003b07602801fa7e5f87d1d96b13c4e9394e1374d5234811f4791d4711a4651845d0f42d09418fb3e8df32cc821c861b46c1ac6417c400c42e80a007e5f64b52c4690f420fa3e4c7318b327c9a2386d1b06b1a8691a0671946418c621805f1604c128450ec1d809fc7e9f77d99b64d925a53c4d5344cd27490fb310c328ca21fc7e1f06d1b06b1a869198631884c11444076027f1f77c5d769da45a14c3ecfa3e4dc30c9c258932448e1fc7e1b46c1ac6a1a067198631885913c4c11444108400b025809fc7edfa7ddac5a15e571534f13a4dd3549d26458fb3e8f9390b82407c1d86d1b06b1a869190631884f1101d809fb7e9f97e1a66716957d5d5613a4dd354ad213ecfa33cc01fc7c1e8731b46c1ac6a1a466190631884f13044096027edf87ddf676d915a15e4e92d4b12b410fb3e8f9378d231cc43009f2447e1f07a1e06e1b46c1ac681986418c6213c4e1304a110300b025809fb7e9f87d5af6719757527430fb3e8f93a8df368d4318c32fc861fc7e1e8741c46d1b06b1a8691a066190631884c114440e0310b81d809fa7ddf67d5db6c19b5a53c4ad2a4a12743d023ecfa3e4eb318c32888e1fc7c1e0741b46c1ac6a1a466190631885313c4c1144410840809f97e1f57c5a5669985a56852d3a4d933491203ecf9350c02fc9822c7f1f07a1b46c1ac6a1a4671986418c4f1384c0c6027e5f87ddd86a10e3e8f9394d02cc9f268882187f1b46c1ac6a1a4681986418c5a1304a114440941d809f67d19860d6850d414f53c4e9354ccfb3e8f93dce430ca327c7c1b46b1a8691986418c4f1384c12a027d993571414ed3a4c52443d0e3e8f92dc9f1f0721b46c1ac6a1a466190631885313045112027d9f57d193609695053d4f13b4e9353ecfa3e4f32386d1b06619063188601384c11444108400fc3d0ec300b020076027d5f46619350d3d4f13b4e9364cd2447cf93d4e533cc02387f1d46d1b06b1a8691986418c6213c4c11444809f557d16430fa3d0d81fc6d1b06b1a869190631885f13c4c1144410c421003d0ec380c42e09420809f44f9384d1334c5244811f46919350cf28ca224487208811fc7c1b46c1ac6a1a46518c611805f160530f43b0e0208093c4e93847cfb3e8f9384761cc721b46c1ac691a0671986418c621846017c5913c4c096024e9344c4fa388c9244811fc6d1b06a1a46819c661946418c621805f16857114440f4250801d809203e8cb218821f06e1b46b1a8691a0671986519063188611805f160451083b0c02c09420076023e4f41c46c1a86819c6619063188611805f1384c12c4a12445110420f43b0e0310c02e0b0250801d808f331c6d1a8691a0671986519063188611805f1645313c4e1304a1144410c400fc3d0ec300b82c09420076023186d1a8691a0671986418c621846017c5a14c4e12c4a114441003f0f42f0b02a07602806007f1fb7e9f97d9f27c5ec7a9e979de273dbe6e5b36b9ab655695493c4b52b4850f3ecfa3e46c1884c114431083d0e0310bc2e0a825806007f1fb7e9f97e1f77d9f57cdf17b1ea79de6795e478dd9755c16e1b16b5aa685865a1655513f4e9324a127499234510c3ecfa3e46d1ae01801fc7e5f87ddf67d5f27c5ea79de6795da68d65575565414c52d404fd3c4e9374d53248d143ecfa3e4771c06d1b06b19e01801fc7edfa7e5f77d9ef781da72dad6697859965509404fd3e4f1374d9344c5304a5264951a46512435053e4dd2747d1b46c1ac6a1a0641804e128310c201801fb7e9f87d5f17c1e174daa649775954f5013f4e9374a1274851e464fb2cc962307b1b46c1ac6a1a4681906217c4a108400b82c806007edfa7e5f87ddf47c1ef769d95d96b5a9665956153d404fd3c4e9374d935499213ecfa3e4cb3246d1b06b190621805f1384a108400c4300b82c806007e5f87ddd96b93f4e9394e1374d5214811f4791a4651845d0b4290841cfa380cf28c9c22c6d1b06b1805f14c3808201801f87ddf67d52f4b91d471143ecfa3e4e0374a02789c26c8f2308b2246d1b06b19c6017c4f13845108310b201801fc7e9865591e42cfb3e4de374d6324c6314c12587f1ec6f1b46c1ac6a1a46819c66190631886017c53138441003d0e020805fc7e5f87d9da661684e9324bd2e414fb3e8f9374cb3049f2747e1f47b1e46d1b06b1a86819c651804e1304a0f430805fc7ddae6a56859559559555494b5293f4e9394e13249d2648cfb3e8f91c8701b46c1ac6718a017f1f77d1b1661685593f4f13a49d26430fa3e4e93547e1c4701b46c1ac6a1a067194621804e0c430076017edfa7ddf666993649654fd374c530499223e8c5308a02747f1f87d1b46c1ac6a1a06518860138380c430805fb7e9f26ad68541133ecfa388d9308b327c951fc7e1f46d1b06b1a868190621804a100380c4300ba017edfa7e5f77d1da755aa5953f4a526495033ecfa3e4de36cc9308962447e1c46d1b06b1a4651886016c4e1283d0c4300b82c805f97e1f47c9a86719b5a1655753b4e9304891a3e8f934cc12ecb62187e1f47b1b46c1ac6a1a067194641804e1304a116017e5f8749a5434fb3e4e6330b12809d2709b22c7e1b46c1ac6a1a46819c651805c13c4e0f4380c430805f97ddf66c99a6654b4c9143ecfa3e4ec380de308bb2749422c7f1f47b1e4741b46c1ac6a1a46819c65188601604e12845108380c2017d9f56718e5a1425013f4f93a4e5303ecfa3e4f8388c228c9f1f46c1ac6a1a0671946013c4e1304a805f66494a5013a4d9344c5224510d3ecf928c9e2747d1cc6d1b06b1a86819c65188601604e0c430805f67d5f464989595404fd3e4e9374d8fb3e8f93d4c91b46c19c6518860128441003b0c4300b82c0ac25082017d5f46493d4e9224811a464f3398d332cc12c0801f86d1b06b1a868194621846017c530ec310c020076017d5f4671424fd3e4dd364d1314c11f464f93249f274962087d1dc6d1b06b1a86819c66194631805815c4e1283b096017d15544d0c3ecf634c7e1b46c1ac6a1a0671886017c4e128450ec310c02f0b82c09420076014fd3a4dd193ecfa3e4e31cc721c06d1b06b1a46819c6519063188611805f16c4e1283d8053a4c4fb39096238801f86d1b06a1a46819c661946418c621805f170570f43b0e0310c0258051a3eccf22c821f46f1b06b1a8691a0671946418c621846017c53110400f43b0e0310b820804f93d8741b46a1a4671986519063188611805f1384d1284811444108400ec380c4300b8250801d804f53786c1a8691a0671946418c621846017c5c1604f1384a110400ec380c4300bc2c0ac25082013746c1a8691a0671986519063188611805f16c581284810c3e0f4310c02c0ac25806007f1fb7e5f5765694f1234751c41cfb3e8f9380bd2388d1ec6f1b46c1ac671886117c4e11043108400f8310bc2e0941d801fc7e5f87dd9664d4c4f1233ecfa3e4df374ca2f4bc2e89c25c7d1f07b1e8781b46c1ac6a1a46819c641845f1605313c4e108400ba007f1f77d1f369d9c66d695955e4fd3c4791b464fa3e4d7334bd2e8911f47b1e86d1b06b1a46819c621845f13c4410840801fc7edfa7e1f76493f485083e8f938cc92f0b923c7c1ec7a1b46c1ac691a0671906117c5814c420b82c801fb7e9f57cdaa669985a5655593f4f11f4791b3ecf9344be2f0962307c1ec7a1b46c1ac691a0641886117c4a0c02e0b2007edfa73dab42cfb3e8e132cc82cc99238872187b1b46c1ac6a1a4681906117c5e16053108400c42e801fb7e5f87d1d9655655413f4851845d063ecfa3e4e037ccb31cbe2f4bc2cca121c7d1f07a1e46e1b46c1ac6a19c641845f1604c128420c4300b82c801fb7e5f87ddce6b5a45a55a5414e4fd3e4f53c4e92b484fb3e8f92708f2308b224771b46c1ac6a19c6117c5d14c451082e0b2007e5f87d1b368993595545454c4f13a4c9234850f3ecf939cce1e8751b86d1b06b1a4681906117c420b82c096007e1f67d5b466d9263d694fd3c4e5384dd23450fb3e8f93a0cf2388d1ec6f1b46c1ac691a0671845f11444108400f42e801f67d5f466d9a629654fd3c4e1374d51e3ecfa3e4f6384cb324bc2387b1b46c1ac691a0671906117c42100310c02e0b2007d9f4669414f13446d1a464f438ccd324bd2d4801e86d1b06b1a468194641846017c570e02e0b025082007d9f5669404f1394e1374d5314811f4791b3eccf2cc8e230811ec761b46c1ac691a066190631845f15c3d0ec2e0b01d801f553914420fa3dc8c1ec6d1b06b1a46819c6417c44108400f43b0e0310b82d0b020076007d19b5453f4e5384dd354791a4650f42cfb3e8cd32c7a1c06d1b06b1a46819c641845f108400b825801f45053d4891b469193e0801f87a1b46c1ac6a1a46819c65190611805f15c45108410ec380c02e0b02a09420076005013f4f93c4912047d1e3ecfa3e4811fc7b1dc751c06d1b06b1a8691a0671986418c6117c570f43b0e0208013f4f1384dd1f464fb3e8e63946b1a8691a0671986519063188611805f1785d16053108400b82c801384dd344cd314c11f2cc9f208801f47c1e86d1b06b1a8691a066194631805f1605714c3b0801d801193eca3270811ec791b06b1a8691a0671946418c621846017c5815c531304a108400e0300b020800fa3e0781b46a1a4671986418c621846017c5313844108411003e0ec380c02e0b0250801d800f73806b1a8691a0671986418c621846017c5e16045110421003d0ec380c42e0b42c0a8200760037c6b1a8691a0671946418c621846017c5d14c4510841100310c02e0b02a0941d7f1fb7ddf67d5f47c1ee7b1d95a5505314b4fd3c4e927484fb3e8f92f8bd2f0ba270971b46c1ac6a19c641885e1745714c45110421002e7f1fb7ddf57cdf1745cd5a53c4e92b49921468fb3e8f93d4f3380cd324c62a0a623c8e2348c22c8a224872187f1ec741bc6d1b06b19c621845f11444108407f1f76b1a263584324a327090208801f07a1b46b1a8691a067198631886117c5713c4c110420b82c0801d7f1f176556480fb3e8ee374c12a89c24c8f2308b224851fc7e1b46c1ac6a1a4671886117c5d16c53138451083d0b82c7f1d44c4a32047e1f0711b46c1ac6a1a46819c661946418c621846017c531383d0ec310c020075fb7e9f97d9f57d1f37c9f07bd655753f4f13a4c92749923484fb3e8f937cde1f87a1c46e1b46c1ac64188310c02e0b1fb7e9ae6b59062c9f26495238822047d1ec6c1ac6a1a46819464188611805f15c531384a108400ec380c02e7edf2765ae579404811a41cfb3e8ed32cc831cc02ccab244872187f1f86d1b06b1a868190621845f178591604c108400c42e095fb765ac50520469063ecfa32cc82d0ab2a88f2308b22487218851b46c1ac641845f1785d1605311442100310b82c7edd04d09f2007f1f4741b46c1ac6a1a46819c661946418c621846017c5815c4a114440ec38094207e9f97a9da731c954d4b4f1193ecf93dcf434ccb314c2304bb2a4a42809f2749c26c942448b1b46c1ac6919c65188601705b1383d0ec380c1fa7cdda575193ecf93c0db324c630cb22bc96244862107c1e86d1b06b1a468194641886016c5a128440f4300b01d7e9ca4808e2007c1ec781b46c1ac6a1a46819c6619063188611805f14c4f130441003d0ec20075f97e1f77d9f57d1f27c5ef7b9685313f4f13a49d26484fb3e8f9374c71f47c1e4781b46c1ac671904f1384c129f97e1a96998c614cf32c8b218812007f1f86d1b06a1a46819c661946418c601384c114440f43b0c430094207e5f1769ad541374d119414fb3e4ef380db324bd2bc982448b1f07a1b46c1ac6a1a467194641805e16c58128420f4310c02c7e5da6993d4d11940cfb2b0a02749c26c8b2106d1b06b19c651805c13c4e0e0310c1f97591f33c821fc7a1b86d1b06b1a8691a0671986418c621846017c5815c451083b0e02e0b025081f87dde676dc87195a5653f47cfa3e4f83d8d433cc430cc02fca7294a32889a258912186d1b06b1a066190631885a1644c110250801d7e1f276d4c4c4fa3e4f237cbc2ccad27c9c2688620c7d1ec6d1b06b1a86819c66190631745a14c4a114440b81d7e1d3464cb2087e1ec6f1b46c1ac6a1a46819c661946418c621846017c531003d0ec310b820075f77cddb6a54b4f93147d023e8f93c4de308b32b49f2689122c7d1ec6d1b06b1a46819c6618c621705a13c4a114440e030075f776da24e13147d043e4dc2b8962488e20c6d1b06b198631885913c4c11040095f772d1a324811f47a1e46d1b06b1a8691a0671986519063188611805f160571384a0ec380c02c094207d93a3ecfa1b46c19c641304b12848114431083d0c42f0b8257d8de31867190631804f1384c1284511043108400f43b0c4300bc2e0b0250801d7d8741b4671906014c4c12844100310c02f0b825081f61c46c19c651906315c4e12845110431083d0ec300b82c075f61b46c1ac671904b12045110421003d0c4300b82c0941d7d86215c441003e0f43c0ec3a0e0360c02d0b02b0a8250882007c1d0701b02c0a7d53c3ecf91b46b19c6211043108411003f0f83d0c02c0a81d7d4df31c6718c6217c4f1384c12845110421003f0f43b0e0310c02e0b02a09420075f51e06d19c6217c4410c400fc3e0ec380c02e0b02a0801d7d46e1ac6718c621844e1304511043108411003f0f83d0ec310c02e0b0257d46d1b06b19c6210c421043e0f4310c02e0b025075f51905815c5414c521304a120400f43b0c4300bc2e0b42c0ac2a0942007c1e0741b06813030077d13f3e8f91b06b19062110300bc2e0b42c0ac2a0941d7d0e0374641886017c4a110400f43b0c4300b82d0b02b09420075f41e46c1906217c441003b0c02f0b82d0b02b0a820075f41bc6b190621846012845110400f4310c02f0b82d0b02b0a825081f41b46c1ac64188451102f0b82d0b02b0a825075f419c5814c5012c4a1204511043108411003f0f83d0ec3a0e4380d8350c4300b82c094200741400c02005c27013449119324b228c9c2448b1b46c1ac6518c6017c5714c3d0e025081bf6f5314891f46cb327c962488e2186d1b06b198631805f160570f43b0941d6f1bb4811a33ccb2d09c22c861b46c1ac631846017c5814c3b0e0200759b6613f4f13a1a8691a067190571304a11444104400f43b0e8380d8350d0320c4300b42c0a828094220801f0741b06819060170580c0240700801651394d4e037c7b1e86b19c64188601304a1144410841100310c02e0b42c6498850d3f4f0c61fc6d1a46819c641885f160531384c12849110421003f0f43b0e0300b82c0ac2909420074110400b0298861d424ecde31c7e1f06d1b0671906217c4f1384d1304a110421003f0e0310c02e0b02561d7b4d917374bc1f47c1b46c1a8691a0671946418c621846017c4c12845110400f4310c02e0b02b5e97949d25304c01ec7a1b46c1ac6a1a46819c6418c621846017c4f1384c128421002e0b1755d120468ff3f4cf334cb3248e2348c22c8a2186d1b06b1a4681845f160530ec380801d5cd724d13140500350d333ccb2cca327c9c26c9a1b46c1ac6a1986518c601605714c3b0e020075715c11f464fe3f0c928ca227c9d258912386d1b0691a06619463180570f43b094205a53f4f13a1ac671884511043108411003f0f83d0c02c0a81d5a13f4f13a1b0671904c1284510c420f4310bc2e095654fd3c4e86b19062110310c02f0b82d0b02b0a82507560578f81e86b1a86919c6619063188611805f160571144410c421003d0ec380c42e094205715b3d87e1b06b1a46719865190631886017c531384c12c4a1144410c421043d0ec300b02007557558f71ec6f1ac6a1a46819c6519063188611805f16c5714c4a0f42e0b155540791b06a1a0671946418c621805f1785814c45108400ec310c02f0b82c0942007550534f51f46c1a46819c6519063188611805f0fc3b0e0310c02e0b02a094200754c1e06d1b06a1a4671986519063188611805f17453114441003e0f43b0e0300b82c0ac2a0801d52d4a1d06d1ac6a1a4671986418c621846017c5c1605313c4c12848110400ec380c4300bc2e0b4250814951c711b86c1ac6a1a46819c6418c621846017c5a1644e1304a11444108400941d515443d0f31fc7c1b46c1ac6819c661946418c621846017c4f13045110250801d50d413e46d1b06a1a4671986418c621805f15c4e1344c1284912044108400c02e0b025509403e46d1b06a1a0671946418c621805f15c531384c12c4a12448110421003d0c02e0b141480fa33ccd324bd23c8e2308b228801e86d1b06b1845f1103b0e02e0b02a0941f069415011a3eccb324bc2388d23087218811ec6d1b06b190621845f110400fc3e0ec380c02e0b02a09420075403247b1b0671885f1103b0e8380c02f0b82d0b02b0a8200753f4f13a4dcfb3e8f91cc721c06d1b06b1a46719062174531404c12c4a1204611043108411003f0f43b0e0300a4250801d050024fd3a2f06c1ac6a1a0671946418c621846017c5c15c531284511043108400f83a0e0360d4330c82e0b02809420074030053f19c6418c621846017c5714c4e1344c11444108410f43b0e0310c02e0b0250801d4f9364c4f9350cf300b327c9a2047f1b46c1ac6819c661946418c621846017c4c11444094204f89f1fc6c1ac671946318857128491144410c421003d0f03b0e0360c02c094204f53b4d0f934ccb304a32809f2749c26c801f86d1b06b1a4671986519063188611805f1283d0ec310c13d2747e1b46b19062180531304a12448110400f43b0c4300bc2e0b025088200741b4f13a4e06d1ac6a1a0641785a16057150531384c12c4811c44108400f43b0e0310c02f0b82d0b02b0a8290942007c1d06c1a0601705813030074f0bd1ac6a1a4671986418c621846017c5815c53128441003b0c4300b82d0b0250813c4ecfa1b467190631886014c4a1244410c42104400fc3e0f43b0c4300b82c094200753a304c01b46c1a46819c661946418c621805f114440f43b0c430094204e86d1b0691a06216c591605714c4c1284410c410f83d0f03b0e8380cc320c02f0b42c0ac2a0a0250882007c1d06c1a060170580b0293a19c6418c621805f110400fc3d0ec380c02e0b02b09420075394dcfa1b46b1a46819c6418c621846017c4e1284410c42104400fc3e0ec380c4300b9384d51f3e8c328ca22588e2087c1b46c1ac6819c6619063188611805f13045110200753830c8e1f06d1ac6819c6619063188611805f1484f130411003f0f83d0ec20075384dd193ecc93089f274912087d1b46c1ac671946418c61180531144410c42104400fc3d0ec310b82007537324c21f46c1ac691a0671946418c621846017c561384a0ec380b42c0ac2a094204dd363ec6c1ac67190621846014c4f114440ec310c02f0b82d0b02b0a825081354d1033ecc926c6c1ac6a19c651906217c5714c4f1384c114380dc330c4300bc2e0b42c0ac2a0813148106408c92688e2286d1b06b1a86919c66190611805f160531444a11444108400f43b0e0310c02e0b02408c200741c0681847d1a41d042889f2388d1b46c1ac691a06619063188611805815c5513c4e1304a11444108400f43b0e0310b82709825088200781d05919414fb27c9d1b46c1a8691a0671946418c621805f15c4f1384a0f43c0e4380c8310c02e0b0250801d3ecfa1b46b1a8691a0671946418c621805f14c4a114420c02c074fa3e46d1ac6a1a46819c6418c621846017c5813844100310b8253e4e61f46d1b06a1a46819c6418c621846017c4e1304a0f43b0c4300b82c394e41fc7c1b46c1ac6a1a46819c6519063188611805f1384c11444108250801d38ce21f87b1b46c1ac6a1a46819c6418c621846017c571304a1083b0e0300b0e1380d42047a1b46c1ac6a1a46819c6519063188611805f1605714c441003b0e02e0942037cde34ccd2006c1ac6a1a46819c661946418c621846017c5815c530f43b0e0250801d374cf288821b46b1a86819c661946418c621846017c5814c4a118451103d0ec2e0942408c200741c0681833ccb1b46c1ac691a0671986519063188611805f1605714c4f11c420f43b0e0370d4330c4300942032cc91b06b1a8691a0671946418c621846017c5714c3d0ec380801d3246c1ac6a1a46819c6418c621846017c53138420f43b0e0320b82c080c931c9d2086c1ac6a1a46819c661946418c621846017c5815c3d0ec3809420318c3230811fc7e1ac6a1a46819c661946418c621846017c53128451103d0ec20074c23047f1f87d1ec6d1b06b1a46819c661946418c621846017c4e1283d0ec380c4300b0c02f47d1f07b1e86d1b06b1a8691a0671986519063188611805f15c4f13044108400c42e094202f0a31f07a1b46c1ac6a1a0671986519063188611805f15c5313c451083d0e0350cc2e0b027098250881e0741628c9f1b46c1a8691a06719865190631886017c5714c3d0ec38094200749f1b46c1a8691a0671946418c621805f15c4a1003d0e0320c02c094230801d0701a0609f2386d1b06b1a8691a06719865190631886017c5815c3b0e0250801d2386d1ac6a1a46819c6418c621846017c581304a108400ec2e094200781d0588e1b46b1a46819c6619063188611805f14c4e134441003f0f43b0c02e0b0250801d1b46719062128491144410c42104400fc3e0c02e0b0250746d190621805f1603d0c02f0b82d0b02b0a8200746c19c631884811444108400fc3e0f4380c02c09c2609422078161b067190621384d110400c4300bc2e0b42c0ac2a0746c1906217c5312849110431003d0c02e0b02b0a81d1ac671904510c421043f0f83d0c42f0b82d0ac2a0941d1ac67190631884511043108410c02e0b02b090230741c068181ac64188601003f0e0370c4300bc2e0b42019c641885312c4811444108410fc3d0e0300b02b0a4200740f0380d018671884510c420f83d0e0310c02e0b02b0941d19c621804a120430f8380dc330c4300b42c0a0200741203008010671906317c53128481144410c400f8310b82c090230741c0681819062114410ec310bc2e0a8250741605405008001906217c581143f0c02f0b82d0b02b0a825074631886017c3d0ec300bc2e0b42c0ac2a094200746017c53110430ec380c4300bc2e0b02a094200745813845110400f43b0e8390e0310c02f0b82d0b02b0a8250882007c1d06c1905c5815c4c1143d0ec3a0c02f0b82d0b02b0a8260942007c1d06c1615c4a1144410c42104400fc3e0f43b0e4380dc27094220801f0781d05803004570ec380d8310c02f0b42c0ac2a094210801f0781d070130300a15c5312845110400f43c0ec3a0d8310c02f0b02b0a8280942007c1e0741c06c1303007010531144410c411003f0f83d0ec3a0e036094200741b050050080114c4410c400f83d0ec380d8310c02e0b02a0801f074531103d0ec3a0dc310c02f0b82d0b02b0a8210801e0741c06c0b01c4e12848114441003d0f03b0d8300bc2e0b42c0ac2a0942408c2007c1d0701a0604c12c4a1203d0e0370d4330c4300bc2c0942006c4c128481144410c42104400fc3e0f43b0e0360cc3009c2508c220781d0701a060161144410c421043f0f83d0ec390e0370c4300b82c0ac2a0a4250801f0741b0681711444108400f4390e0320c02e0b0290a0250882007c1d0701b0681805c150140300801110420e8380d8350cc310c02f0b82d0b02a0a4280942007c1d0681905c161003e0f43b0e0310c02f0b82d0b02b0a829094210801f0781d0700e0340b0283b0c4300bc2c0a8250842007c1e0741c06c120340c02c0a01c04 19 6 10 (unpackF 0x7e9b46457da11c06001b3a00b677469abe003d470075e4521fda27005dd55200b3b01f4e2cac8c142057ec34e3ee3300997839ca8fccc3dd2574d9d3e2a40d4193ef640796e0361daac1c9102cead47ac0c0dae90027579e6bcfd020e900301eea9f38a4136f438f01a72c93b24b8b92f3546b6371b58bf5a882561200159d4a407d5f2625d12528eb81980a7f5faeb786e50435b17c5de80074005070d2a3da23a0a100b6230ee1001a00a28c81c402a7293e2be7631685170698ba241c72dcc5735a1995002878483ba9c18711c6f2360cdc3f5c004c5e44ed884097ee419000cb0046d630bc47802d585821decea5a2d4800509cdb46ecf08f16dcae739d649a2cd5100de5cc2a6c7005a8e002d0032009abf857703187fbbe0ebbc2fd39c11b200f46ab4e3708a00d0011eed4ddfdd0018adbe6e0b609db3ec2e6700b85b425937ac0f4a00c6173de4008d92377e69c3e883864c51c83e5baf008abb00056cf4f20014bf164eb98e762f00ef02d20095b166e1d90415e60072c4494b4489e2ba53080097c82254dbcc10556f83bd312aa9220012b0ab9403913cf0c9640fdb7c0c73a0b76adf84002a00d700673bb89e66617b35abd11b5465f0003c6800c5e5bd907950070a76f5ce758271b569ad5645aa84db7a096c9fae6242d588595e1e89a31aa80032000e001da3be00e6c7486d7b00942991f143384fcbc29c13872e790019268da5d8d74ff39baf34684d969d0055216162330d3f6560a63a533199d80bb9 8 j)
def qyZ (j : Nat) : Bool := dagCheckNodeF (m 726) (g 726) (hintBounds qyV (qyY j)) 549 (dagTraceF (m 726) (s 726) 12 qyW) qyX j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qy0 : ∀ j, 0 ≤ j → j < 549 → qyZ j = true := by
  intro j hj hlt
  interval_cases j <;> (as_aux_lemma => decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem qy1 : cert 726 :=
  lowerFull (kc qcX (kc qcY (kc qcZ (kc qc0 (kc qc1 (kc qc2 (kc qc3 (kc qc4 (kc qc5 (kc qc6 (kc qc7 (kc qc8 (kc qc9 (kc qda (kc qdb (kc qdc (kc qdd (kc qde (kc qdf (kc qdg (kc qdh (kc qdi (kc qdp (kc qdw (kc qdx (kc qdy (kc qdF (kc qdG (kc qdH (kc qdO (kc qdP (kc qdQ (kc qdR (kc qdS (kc qdT (kc qd0 (kc qd1 (kc qd2 (kc qd3 (kc qd4 (kc qd5 (kc qd6 (kc qd7 (kc qd8 (kc qd9 (kc qea (kc qeb (kc qec (kc qed (kc qee (kc qef (kc qeg (kc qeh (kc qei (kc qej (kc qek (kc qel (kc qem (kc qen (kc qeo (kc qep (kc qeq (kc qer (kc qes (kc qet (kc qeu (kc qev (kc qew (kc qex (kc qey (kc qez (kc qeA (kc qeB (kc qeC (kc qeD (kc qeE (kc qeF (kc qeG (kc qeH (kc qeI (kc qeJ (kc qeK (kc qeL (kc qeM (kc qeN (kc qeO (kc qeP (kc qeQ (kc qeR (kc qeY (kc qeZ (kc qe0 (kc qe1 (kc qe2 (kc qe3 (kc qfa (kc qfb (kc qfc (kc qfd (kc qfe (kc qff (kc qfg (kc qfh (kc qfi (kc qfp (kc qfq (kc qfr (kc qfy (kc qfz (kc qfA (kc qfI (kc qfJ (kc qfK (kc qfL (kc qfM (kc qfN (kc qfO (kc qfP (kc qfQ (kc qfR (kc qfS (kc qfT (kc qf1 (kc qf2 (kc qf3 (kc qf4 (kc qf5 (kc qf6 (kc qgd (kc qge (kc qgf (kc qgm (kc qgn (kc qgo (kc qgv (kc qgw (kc qgx (kc qgy (kc qgz (kc qgA (kc qgB (kc qgC (kc qgD (kc qgE (kc qgF (kc qgG (kc qgH (kc qgI (kc qgJ (kc qgK (kc qgL (kc qgM (kc qgN (kc qgO (kc qgP (kc qgQ (kc qgR (kc qgS (kc qgT (kc qgU (kc qgV (kc qgW (kc qgX (kc qgY (kc qg6 (kc qg7 (kc qg8 (kc qg9 (kc qha (kc qhb (kc qhq (kc qhr (kc qhs (kc qht (kc qhu (kc qhv (kc qhw (kc qhx (kc qhy (kc qhz (kc qhA (kc qhB (kc qhC (kc qhD (kc qhE (kc qhF (kc qh2 (kc qh3 (kc qh4 (kc qh5 (kc qh6 (kc qh7 (kc qh8 (kc qh9 (kc qia (kc qib (kc qic (kc qid (kc qim (kc qin (kc qio (kc qip (kc qiq (kc qir (kc qis (kc qit (kc qiu (kc qiv (kc qiw (kc qix (kc qiy (kc qiz (kc qiA (kc qiB (kc qiC (kc qiD (kc qiE (kc qiF (kc qiG (kc qiH (kc qiI (kc qiJ (kc qil (kc qiK (kc qiL (kc qi0 (kc qi1 (kc qi2 (kc qi3 (kc qi4 (kc qi5 (kc qjc (kc qjd (kc qje (kc qjf (kc qjg (kc qjh (kc qjo (kc qjp (kc qjq (kc qjr (kc qjs (kc qjt (kc qjB (kc qjC (kc qjD (kc qjE (kc qjF (kc qjG (kc qjV (kc qjW (kc qjX (kc qj6 (kc qj7 (kc qj8 (kc qj9 (kc qka (kc qkb (kc qkt (kc qku (kc qkv (kc qkw (kc qkx (kc qky (kc qkW (kc qkX (kc qkY (kc qkZ (kc qk0 (kc qk1 (kc qk2 (kc qk3 (kc qk4 (kc qk5 (kc qk6 (kc qk7 (kc qk8 (kc qk9 (kc qla (kc qli (kc qlj (kc qlk (kc qll (kc qlm (kc qln (kc qlo (kc qlp (kc qlq (kc qlr (kc qls (kc qlt (kc qlu (kc qlv (kc qlw (kc qlx (kc qly (kc qlz (kc qlA (kc qlB (kc qlC (kc qlD (kc qlE (kc qlF (kc qlG (kc qlH (kc qlI (kc qlJ (kc qlK (kc qlL (kc qlU (kc qlV (kc qlW (kc qlX (kc qlY (kc qlZ (kc ql0 (kc ql1 (kc ql2 (kc ql3 (kc ql4 (kc ql5 (kc ql6 (kc ql7 (kc ql8 (kc qmg (kc qmh (kc qmq (kc qmr (kc qms (kc qmt (kc qmu (kc qmv (kc qmw (kc qmx (kc qmy (kc qmz (kc qmA (kc qmB (kc qmC (kc qmD (kc qmE (kc qmF (kc qmG (kc qmH (kc qmI (kc qmf (kc qmJ (kc qmK (kc qmL (kc qmM (kc qmN (kc qmO (kc qmP (kc qmX (kc qmY (kc qmZ (kc qm0 (kc qnb (kc qnc (kc qnd (kc qna (kc qne (kc qnl (kc qnm (kc qnn (kc qno (kc qnp (kc qnq (kc qnB (kc qnA (kc qnC (kc qnD (kc qnE (kc qnF (kc qmW (kc qnG (kc qnH (kc qn0 (kc qn1 (kc qn2 (kc qob (kc qoc (kc qoa (kc qod (kc qoe (kc qof (kc qor (kc qos (kc qot (kc qoq (kc qoK (kc qpg (kc qph (kc qpi (kc qpj (kc qpk (kc qpl (kc qpm (kc qpn (kc qpo (kc qpp (kc qoJ (kc qpy (kc qpz (kc qpf (kc qpA (kc qpB (kc qpC (kc qpD (kc qpE (kc qpF (kc qpG (kc qpH (kc qpO (kc qpP (kc qpQ (kc qpR (kc qpS (kc qqc (kc qqd (kc qqm (kc qqn (kc qqo (kc qqp (kc qql (kc qqq (kc qqr (kc qqs (kc qqt (kc qqb (kc qqu (kc qqC (kc qqD (kc qqE (kc qqF (kc qqB (kc qqG (kc qqQ (kc qqR (kc qqS (kc qqT (kc qqU (kc qqV (kc qq3 (kc qq4 (kc qq5 (kc qrg (kc qrh (kc qri (kc qrf (kc qq2 (kc qrj (kc qrk (kc qrl (kc qru (kc qrv (kc qrw (kc qrx (kc qrN (kc qrO (kc qrt (kc qrP (kc qrY (kc qrZ (kc qrM (kc qr0 (kc qr1 (kc qr2 (kc qr3 (kc qr4 (kc qr5 (kc qr6 (kc qrX (kc qsu (kc qsv (kc qsw (kc qsE (kc qsF (kc qsG (kc qsD (kc qsH (kc qsI (kc qtq (kc qtr (kc qts (kc qtt (kc qtX (kc qtY (kc qt8 (kc qtp (kc qt9 (kc qua (kc qtW (kc qt7 (kc quz (kc quA (kc quy (kc qvl (kc qvm (kc qvk (kc qwT (kc qwU (kc qwV (kc qx4 (kc qx5 (kc qx6 (kc qx3 (kc qx7 (kc qx8 (kc qyr (kc qyq (kc qys (kc qyS (kc qyT (kc qyU (kb0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel) qy0

def wg : List Gate := [⟨GateOp.and, [2, 4]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [13, 18]⟩]
theorem wfits : Monotone2 ⟨wg, 19⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 19⟩ (List.ofFn x) = Nat.testBit (4276677312 * 2 ^ 32 + 3974135808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4276677312 * 2 ^ 32 + 3974135808)) (14 - 1) := by
  rw [show canon fullMask (4276677312 * 2 ^ 32 + 3974135808) = (g 726) by decide]
  exact qy1

end PEqualNP.Outside.L_meta_48823

theorem PEqualNP.Outside.L_meta_48823 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677312 * 2 ^ 32 + 3974135808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677312 * 2 ^ 32 + 3974135808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_48823.table2_from_lowerBin (4276677312 * 2 ^ 32 + 3974135808) 14 PEqualNP.Outside.L_meta_48823.root_lb PEqualNP.Outside.L_meta_48823.wg 19 rfl PEqualNP.Outside.L_meta_48823.wfits PEqualNP.Outside.L_meta_48823.weval

