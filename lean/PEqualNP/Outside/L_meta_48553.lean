import PEqualNP.Defs

/-
  The explicit NOT-count search, checker, soundness proof, and circuit bridge are
  copied from merged L_meta_49069 in this Apache-2.0 repository. New here are the
  samples and restriction tables for this six-input function, their checked bounds,
  and the fourteen-gate monotone circuit.
-/

namespace PEqualNP.Outside.L_meta_48553
def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffdffef 64) 0xffafff7ffd7ffd7f) 64) 0xfd6fff6fffafffb6) 64) 0xddffbffeeaffdfff) 64) 0x75bbbfffdb6fffee) 64) 0xffff5affff7fff77) 64) 0xfffaffff7fff7fff) 64) 0x0)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2000 64) 0x8a44400024900011) 64) 0xa50000800088) 64) 0x5000080008000) 64) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40020010 64) 0x50008002800280) 64) 0x290009000500049) 64) 0x2200400115000000) 64) 0x0) 64) 0x0) 64) 0x0) 64) 0x0)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffe3ffe300007 64) 0xffc7ffc300ffdfff) 64) 0x500006f000cc077) 64) 0xc0901de7029e0503) 64) 0x33019f381ab10366) 64) 0x1b701b700000000) 64) 0xe4c7261) 64) 0xc9a593164d3e4c3e) 64) 0x4c66532759875986) 64) 0x44c99cd60a64c000) 64) 0x43bbfffc36fffee) 64) 0x1a00007fff70) 64) 0x200007fff7fff) 64) 0xaaaaaaaaaaaaaaaa)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffc0003f 64) 0xfe00003ffe800000) 64) 0x7ffd80e001fff) 64) 0x710002a51841c4a2) 64) 0x443148a314cb0115) 64) 0x1d0a8918a8d9152b) 64) 0xa920a9b00000000) 64) 0x11b48da7) 64) 0x36826d2db403b52b) 64) 0xb501ad40aea4eeb0) 64) 0x9c36877ae21b4000) 64) 0x718380001860000e) 64) 0xffff42ffff000077) 64) 0xfffaffff00007fff) 64) 0xcccccccccccccccc)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff00007ff80 64) 0x3ffe800007ff87) 64) 0xffd0000060001fff) 64) 0x74000559009c094c) 64) 0x498293252b332c2a) 64) 0xa115512957192ad3) 64) 0x156b156200000000) 64) 0x2139c9ca) 64) 0x270b4e49386b3943) 64) 0x3909ce0ccf288f10) 64) 0xc927267ce8939fff) 64) 0x1b800001b00000e) 64) 0xffff580000000077) 64) 0xfffaffff7fff0000) 64) 0xf0f0f0f0f0f0f0f0)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffe00000007ffbf 64) 0xfe8000000007ffb0) 64) 0x6effc000) 64) 0x9922a001188) 64) 0x8d24e2404c24284c) 64) 0xc626620264204c9c) 64) 0x264c264c00000000) 64) 0x3add16ec) 64) 0x5b8bb76edd4cdc4c) 64) 0xdc2af769738973a2) 64) 0xdd5ba99e2aaddfff) 64) 0x740000001b6fffe0) 64) 0x5affff7fff00) 64) 0x2ffff7fff7fff) 64) 0xff00ff00ff00ff00)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffefff7ffd00000 64) 0x7ffb7) 64) 0xffd7ffdb00000000) 64) 0xe1c32d55e0f) 64) 0x7038070382d70) 64) 0xf8387c3387c070e0) 64) 0x3870387000000000) 64) 0x3ce1e70f) 64) 0x9c2c3870e070e070) 64) 0xe04cf86e7c2e7c36) 64) 0x119c31e040ce1fff) 64) 0x75bbbfffc0000000) 64) 0x5affff7fff77) 64) 0xfff8000000000000) 64) 0xffff0000ffff0000)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffefff7ffd7ffbf 64) 0xfebffebffeb00000) 64) 0x0) 64) 0xfe03ad99ff0) 64) 0xdb7fc067fc0007f) 64) 0x3f8003f8007f00) 64) 0x3f803f8000000000) 64) 0x3f01f80f) 64) 0xe02fc07f017f017f) 64) 0x16f000f800f8004) 64) 0x1e03e0080f01fff) 64) 0x75bbbfffdb6fffee) 64) 0xffff000000000000) 64) 0x0) 64) 0xffffffff00000000)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffdffef 64) 0xffafff7ffd7ffd7f) 64) 0xfd6fff6fffafffb6) 64) 0xddffbffeeaffdfff) 64) 0x75bbbfffdb6fffee) 64) 0xffff5affff7fff77) 64) 0xfffaffff7fff7fff) 64) 0xfeeaeac0eec0e800)
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 479
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tstCore (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (tstCore d l e v F) (Nat.beq (cov d l v) l)
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(63, 79), (79, 95), (95, 112), (112, 114), (114, 131), (131, 135), (135, 151), (151, 168), (168, 170), (170, 173), (173, 175), (175, 192), (192, 196), (196, 212), (212, 215), (215, 218), (218, 221), (221, 238), (238, 242), (242, 246), (246, 249), (249, 251), (251, 255), (255, 269)]
def segsY : List (ℕ × ℕ) := [(269, 280), (280, 282), (282, 284), (284, 288), (288, 302), (302, 313), (313, 317), (317, 320), (320, 323), (323, 326), (326, 340), (340, 342), (342, 356), (356, 359), (359, 372), (372, 375), (375, 377), (377, 391), (391, 393), (393, 407), (407, 409), (409, 423), (423, 436), (436, 438), (438, 452), (452, 465), (465, 478)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tstCore_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tstCore (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hm.1.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simpa only [tst, hcov] using tstCore_sound X hs hm hk
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_48553.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_48553.X → L_meta_48553.X → Bool) → List L_meta_48553.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_48553.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_48553.X → L_meta_48553.X → Bool) → List L_meta_48553.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48553.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_9
def cutMasks : List ℕ := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe4c7261 64) 0xc9a593164d7ffc7f) 64) 0xfc66532fff8fff86) 64) 0x45ffbffe0a64c0de) 64) 0x43bbfffc36fffee) 64) 0x53c1a06667fff70) 64) 0x356206cc7fff7fff) 64) 0xaaaaaaaaaaaaaaaa), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11b48daf 64) 0xff826d7ffc03b57f) 64) 0xfd01ad40aeafffb0) 64) 0x9c36bffee21b454a) 64) 0x718389449862914e) 64) 0xffff42ffff151277) 64) 0xfffaffff15247fff) 64) 0xcccccccccccccccc), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2139ffea 64) 0x270fff49387ffd43) 64) 0x390fff0fffa88f10) 64) 0xc9273ffee8939fff) 64) 0x1b812989b05264e) 64) 0xffff5855422aa277) 64) 0xfffaffff7fff2ac4) 64) 0xf0f0f0f0f0f0f0f0), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffd16ec 64) 0x5b8fff7ffd4cdc4c) 64) 0xdc2fff69738973a2) 64) 0xddffa99e2aaddfff) 64) 0x740023111b6fffe0) 64) 0x98485affff7fff04) 64) 0xc842ffff7fff7fff) 64) 0xff00ff00ff00ff00), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffdffef 64) 0xffac3870e070e070) 64) 0xe04fff6fffafffb6) 64) 0x119c31e040ce1fff) 64) 0x75bbbfffc00e0700) 64) 0xe0705affff7fff77) 64) 0xfff8e1c070e070e0) 64) 0xffff0000ffff0000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffdffef 64) 0xffafff7ffd7ffd7f) 64) 0xfd6f000f800f8004) 64) 0x1e03e0080f01fff) 64) 0x75bbbfffdb6fffee) 64) 0xffff00fe007f0007) 64) 0xf000fe007f007f00) 64) 0xffffffff00000000), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffdffef 64) 0xffafff7ffd41b141) 64) 0xb10fff68a628a630) 64) 0xdd362328e0ffdfff) 64) 0x75a23f105a4fc420) 64) 0xffff50ffff7cc107) 64) 0xfff8ffff7c917c91) 64) 0x5555555555555555), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffdffe8 64) 0xc92fff52497ffd54) 64) 0x486fff6fffab1106) 64) 0xc1ffb88408ffdfff) 64) 0x45383fffd30fffe8) 64) 0xd66958d5c57fff46) 64) 0xae48d5a97fff6ac9) 64) 0x3333333333333333), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffc362f 64) 0xffa4b17ffd14c47f) 64) 0xfd663163308fffb6) 64) 0x1dff998202ffd54d) 64) 0x7483bfffc86fffe4) 64) 0xa99902ffff7fff25) 64) 0x51c8aa5955297fff) 64) 0xf0f0f0f0f0f0f0f), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x521ffef 64) 0xffa44811207ffd7f) 64) 0xfd65080fffafffb6) 64) 0xa43ffeeaffccdb) 64) 0x21bbbfffc1263b6e) 64) 0xffff0a6673333b77) 64) 0xfffa66c733673367) 64) 0xff00ff00ff00ff), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x31c18e0 64) 0x638fff7ffd7ffd7f) 64) 0xfd63070183818380) 64) 0xddffbffeeaffc3c7) 64) 0x101103e1db6fffee) 64) 0xffff001e0f0f0710) 64) 0xf07affff7fff7fff) 64) 0xffff0000ffff), (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfc07e0 64) 0x1f803f00fc00fc00) 64) 0xfc0fff6fffafffb6) 64) 0xddffbffeeaffc03f) 64) 0x8801fc00007e2) 64) 0x7f5affff7fff77) 64) 0xfffaffff7fff7fff) 64) 0xffffffff)]
def exclusions : List ℕ := []
def kz (Z : ℕ) : ℕ := if Z < 4096 then (List.range 12).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (cutMasks.getD i 0) else x) 0 else exclusions.getD (Z-4096) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section parameterChecks
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end parameterChecks
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section initialState
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 33
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end initialState
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_48553.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_48553.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def rows3g0 : List (ℕ × ℕ) := [(14, 2), (22, 2), (25, 2), (37, 2), (38, 2), (41, 2), (49, 2), (50, 2)]
def rows3g1 : List (ℕ × ℕ) := [(52, 2), (70, 4), (74, 1), (76, 1), (82, 2), (84, 2), (88, 2), (98, 2)]
def rows3g2 : List (ℕ × ℕ) := [(100, 2), (104, 2), (112, 2), (133, 1), (137, 2), (140, 2), (145, 2), (148, 1)]
def rows3g3 : List (ℕ × ℕ) := [(152, 1), (161, 4), (164, 2), (168, 1), (176, 2), (196, 2), (200, 4), (208, 2)]
def rows3g4 : List (ℕ × ℕ) := [(224, 2), (259, 2), (265, 2), (266, 2), (273, 2), (274, 1), (280, 1), (289, 2)]
def rows3g5 : List (ℕ × ℕ) := [(290, 1), (296, 1), (304, 2), (322, 2), (328, 4), (336, 2), (352, 2), (385, 2)]
def rows3g6 : List (ℕ × ℕ) := [(392, 1), (400, 1), (416, 1), (448, 2), (515, 2), (517, 1), (518, 2), (529, 1)]
def rows3g7 : List (ℕ × ℕ) := [(530, 2), (532, 2), (545, 2), (546, 2), (548, 4), (560, 4), (578, 2), (580, 2)]
def rows3g8 : List (ℕ × ℕ) := [(592, 2), (608, 2), (641, 1), (644, 1), (656, 1), (672, 2), (769, 2), (770, 2)]
def rows3g9 : List (ℕ × ℕ) := [(784, 1), (800, 1), (1027, 2), (1029, 1), (1030, 2), (1033, 1), (1034, 1), (1036, 1)]
def rows3g10 : List (ℕ × ℕ) := [(1057, 2), (1058, 1), (1060, 2), (1064, 1), (1090, 1), (1092, 1), (1096, 2), (1120, 2)]
def rows3g11 : List (ℕ × ℕ) := [(1153, 1), (1156, 2), (1160, 2), (1184, 1), (1216, 2), (1281, 2), (1282, 4), (1288, 2)]
def rows3g12 : List (ℕ × ℕ) := [(1312, 2), (1344, 2), (1537, 2), (1538, 2), (1540, 1), (1568, 1), (1792, 2), (2051, 2)]
def rows3g13 : List (ℕ × ℕ) := [(2053, 2), (2054, 2), (2057, 1), (2058, 1), (2060, 1), (2065, 1), (2066, 1), (2068, 1)]
def rows3g14 : List (ℕ × ℕ) := [(2072, 1), (2114, 1), (2116, 1), (2120, 2), (2128, 2), (2177, 2), (2180, 4), (2184, 2)]
def rows3g15 : List (ℕ × ℕ) := [(2192, 2), (2240, 2), (2305, 2), (2306, 4), (2312, 2), (2320, 2), (2368, 2), (2561, 4)]
def rows3g16 : List (ℕ × ℕ) := [(2562, 2), (2564, 2), (2576, 2), (2688, 2), (2816, 2), (3073, 4), (3074, 2), (3076, 2)]
def rows3g17 : List (ℕ × ℕ) := [(3080, 2), (3200, 2), (3328, 2), (3584, 2)]
def rt3 : List (ℕ × ℕ) := rows3g0 ++ rows3g1 ++ rows3g2 ++ rows3g3 ++ rows3g4 ++ rows3g5 ++ rows3g6 ++ rows3g7 ++ rows3g8 ++ rows3g9 ++ rows3g10 ++ rows3g11 ++ rows3g12 ++ rows3g13 ++ rows3g14 ++ rows3g15 ++ rows3g16 ++ rows3g17
def rows2g0 : List (ℕ × ℕ) := [(3, 3), (5, 2), (6, 5), (9, 3)]
def rows2g1 : List (ℕ × ℕ) := [(10, 2), (12, 2), (17, 3), (18, 3)]
def rows2g2 : List (ℕ × ℕ) := [(20, 3), (24, 2), (33, 5), (34, 3)]
def rows2g3 : List (ℕ × ℕ) := [(36, 5), (40, 2), (48, 5), (66, 5)]
def rows2g4 : List (ℕ × ℕ) := [(68, 5), (72, 5), (80, 6), (96, 6)]
def rows2g5 : List (ℕ × ℕ) := [(129, 5), (132, 5), (136, 5), (144, 4)]
def rows2g6 : List (ℕ × ℕ) := [(160, 5), (192, 5), (257, 6), (258, 5)]
def rows2g7 : List (ℕ × ℕ) := [(264, 5), (272, 4), (288, 4), (320, 5)]
def rows2g8 : List (ℕ × ℕ) := [(384, 2), (513, 5), (514, 6), (516, 5)]
def rows2g9 : List (ℕ × ℕ) := [(528, 5), (544, 5), (576, 3), (640, 2)]
def rows2g10 : List (ℕ × ℕ) := [(768, 3), (1025, 5), (1026, 5), (1028, 4)]
def rows2g11 : List (ℕ × ℕ) := [(1032, 3), (1056, 4), (1088, 3), (1152, 3)]
def rows2g12 : List (ℕ × ℕ) := [(1280, 5), (1536, 3), (2049, 5), (2050, 5)]
def rows2g13 : List (ℕ × ℕ) := [(2052, 5), (2056, 3), (2064, 3), (2112, 3)]
def rows2g14 : List (ℕ × ℕ) := [(2176, 5), (2304, 5), (2560, 5), (3072, 5)]
def rt2 : List (ℕ × ℕ) := rows2g0 ++ rows2g1 ++ rows2g2 ++ rows2g3 ++ rows2g4 ++ rows2g5 ++ rows2g6 ++ rows2g7 ++ rows2g8 ++ rows2g9 ++ rows2g10 ++ rows2g11 ++ rows2g12 ++ rows2g13 ++ rows2g14
def rows1g0 : List (ℕ × ℕ) := [(1, 8)]
def rows1g1 : List (ℕ × ℕ) := [(2, 8)]
def rows1g2 : List (ℕ × ℕ) := [(4, 8)]
def rows1g3 : List (ℕ × ℕ) := [(8, 6)]
def rows1g4 : List (ℕ × ℕ) := [(16, 7)]
def rows1g5 : List (ℕ × ℕ) := [(32, 9)]
def rows1g6 : List (ℕ × ℕ) := [(64, 9)]
def rows1g7 : List (ℕ × ℕ) := [(128, 8)]
def rows1g8 : List (ℕ × ℕ) := [(256, 9)]
def rows1g9 : List (ℕ × ℕ) := [(512, 8)]
def rows1g10 : List (ℕ × ℕ) := [(1024, 8)]
def rows1g11 : List (ℕ × ℕ) := [(2048, 8)]
def rt1 : List (ℕ × ℕ) := rows1g0 ++ rows1g1 ++ rows1g2 ++ rows1g3 ++ rows1g4 ++ rows1g5 ++ rows1g6 ++ rows1g7 ++ rows1g8 ++ rows1g9 ++ rows1g10 ++ rows1g11
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
def rt : List (ℕ × ℕ) := (rt1 ++ rt2 ++ rt3).filter (fun e => decide (4 ≤ e.2))
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
lemma imp_ts {E Q : List (ℕ × ℕ)} {L : ℕ} (hE : E = [] ∨ ∃ p ∈ six, E = [p] ∧ Imp [] 0 L) (hp : pOk 0 Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (h : ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 (L - 1) t p.1 p.2 = false) : Imp E 0 L :=
  imp_of hE hp hL hI (Or.inr h)
lemma one {E Q : List (ℕ × ℕ)} {K t : ℕ} (h : chk E Q 0 K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q 0 K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g0ok : rows3g0.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g1ok : rows3g1.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g2ok : rows3g2.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g3ok : rows3g3.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g4ok : rows3g4.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g5ok : rows3g5.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g6ok : rows3g6.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g7ok : rows3g7.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g8ok : rows3g8.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g9ok : rows3g9.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g10ok : rows3g10.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g11ok : rows3g11.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g12ok : rows3g12.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g13ok : rows3g13.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g14ok : rows3g14.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g15ok : rows3g15.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g16ok : rows3g16.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows3g17ok : rows3g17.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g0ok : rows2g0.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g1ok : rows2g1.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g2ok : rows2g2.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g3ok : rows2g3.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g4ok : rows2g4.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g5ok : rows2g5.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g6ok : rows2g6.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g7ok : rows2g7.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g8ok : rows2g8.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g9ok : rows2g9.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g10ok : rows2g10.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g11ok : rows2g11.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g12ok : rows2g12.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g13ok : rows2g13.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows2g14ok : rows2g14.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g0ok : rows1g0.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g1ok : rows1g1.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g2ok : rows1g2.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g3ok : rows1g3.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g4ok : rows1g4.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g5ok : rows1g5.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g6ok : rows1g6.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g7ok : rows1g7.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g8ok : rows1g8.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g9ok : rows1g9.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g10ok : rows1g10.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows1g11ok : rows1g11.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel
theorem r3 : rt3.all (fun e => okE [] (pr [] e.1) e) = true := by
  simp only [rt3, List.all_append, Bool.and_true, rows3g0ok, rows3g1ok, rows3g2ok, rows3g3ok, rows3g4ok, rows3g5ok, rows3g6ok, rows3g7ok, rows3g8ok, rows3g9ok, rows3g10ok, rows3g11ok, rows3g12ok, rows3g13ok, rows3g14ok, rows3g15ok, rows3g16ok, rows3g17ok]
lemma i3 : ∀ e ∈ rt3, Imp [] e.1 e.2 := okAll (T := []) r3 (by simp)
theorem r2 : rt2.all (fun e => okE [] (pr rt3 e.1) e) = true := by
  simp only [rt2, List.all_append, Bool.and_true, rows2g0ok, rows2g1ok, rows2g2ok, rows2g3ok, rows2g4ok, rows2g5ok, rows2g6ok, rows2g7ok, rows2g8ok, rows2g9ok, rows2g10ok, rows2g11ok, rows2g12ok, rows2g13ok, rows2g14ok]
lemma i2 : ∀ e ∈ rt2, Imp [] e.1 e.2 := okAll r2 i3
theorem r1 : rt1.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by
  simp only [rt1, List.all_append, Bool.and_true, rows1g0ok, rows1g1ok, rows1g2ok, rows1g3ok, rows1g4ok, rows1g5ok, rows1g6ok, rows1g7ok, rows1g8ok, rows1g9ok, rows1g10ok, rows1g11ok]
lemma i1 : ∀ e ∈ rt1, Imp [] e.1 e.2 := okAll r1 (apI i2 i3)
lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := fun e he => (apI (apI i1 i2) i3) e (List.mem_of_mem_filter he)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_p : pOk 0 rt = true := by decide +kernel
namespace BinarySplit
noncomputable section binaryPartitions
lemma choiceFold {α} (P : α → Bool) (xs : List α) :
    List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec ih true (P a)) xs = xs.any P := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change Bool.rec _ true (P a) = (P a || xs.any P); rw [ih]; cases P a <;> rfl

lemma combineChoice (flag a b c d : Bool) :
    (Bool.rec (motive := fun _ => Bool) a b flag || Bool.rec (motive := fun _ => Bool) c d flag) =
    Bool.rec (motive := fun _ => Bool) (a||c) (b||d) flag := by cases flag <;> rfl
lemma testUnion (d : Bool) (l e : Nat) (v : List W) (F G : Nat → Bool) :
    (tst d l e v F || tst d l e v G) = tst d l e v (fun y => F y || G y) := by
  simp only [tst,tstCore,combineChoice,Bool.or_self]

lemma sub_step (d : Bool) (l c : ℕ) (w : W) (v : List W) (h : List W → Bool) :
    anySub d l (w :: v) c h =
      (anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) ||
      (Nat.beq (Nat.lor c (cov d l v)) l && anySub d l v c h)) := by
  change Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l))
    true (anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r))) = _
  cases e : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) <;>
    cases f : Nat.beq (Nat.lor c (cov d l v)) l <;> rfl
lemma or_and_merge (a b c d e : Bool) :
    ((a || (e && b)) || (c || (e && d))) = ((a || c) || (e && (b || d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
lemma subUnion (d : Bool) (l : ℕ) (v : List W) : ∀ c (F G : List W → Bool),
    (anySub d l v c F || anySub d l v c G) =
    anySub d l v c (fun r => F r || G r) := by
  induction v with
  | nil => intro c F G; rfl
  | cons w r ih =>
    intro c F G
    simp only [sub_step,or_and_merge,ih]


def binaryPair (P : Bool → Bool) (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  (P false && h a.w c.w (Nat.xor (Nat.land a.u c.s) a.u) (Nat.xor (Nat.land c.u a.s) c.u)
    (Nat.land a.s c.s) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) ||
  (P true && h a.w c.w (Nat.land a.u c.q) (Nat.land c.u a.q)
    (Nat.lor a.s c.s) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b))
lemma choose_true (a b : Bool) : Bool.rec (motive := fun _ => Bool) a true b = (b || a) := by cases b <;> rfl
lemma binaryPair_all (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) :
    binaryPair (fun _ => true) h a c = pair h a c := by
  cases a; cases c; simp only [pair,binaryPair,Bool.true_and,choose_true]
lemma bool_dist4 (a b c d x y : Bool) :
    (((a && x) || (b && y)) || ((c && x) || (d && y))) =
    (((a || c) && x) || ((b || d) && y)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> rfl
lemma binaryPair_union {U A B : Bool → Bool} (u : ∀ d, U d = (A d || B d))
    (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) :
    (binaryPair A h a c || binaryPair B h a c) = binaryPair U h a c := by
  simp only [binaryPair,u,bool_dist4]
lemma scanUnion (p q : X → Bool) (xs : List X) :
    (scan p xs || scan q xs) = scan (fun x => p x || q x) xs := by
  have asAny (f : X → Bool) : scan f xs = xs.any f := choiceFold f xs
  apply Bool.eq_iff_iff.2
  simp only [asAny,Bool.or_eq_true,List.any_eq_true]
  constructor
  · rintro (⟨w,hw,h⟩ | ⟨w,hw,h⟩)
    · exact ⟨w,hw,Or.inl h⟩
    · exact ⟨w,hw,Or.inr h⟩
  · rintro ⟨w,hw,h | h⟩
    · exact Or.inl ⟨w,hw,h⟩
    · exact Or.inr ⟨w,hw,h⟩
lemma pairsCStep (H : ℕ) (f : X → X → Bool) (a : X) (r : List X) :
    pairsC H f (a :: r) = (scan (fun x =>
      Bool.rec (motive := fun _ => Bool) false (f a x) (hb H (Nat.add a.s x.s))) r || pairsC H f r) := by
  exact choose_true _ _
lemma disj_shuffle (a b c d : Bool) : ((a||b)||(c||d)) = ((a||c)||(b||d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
lemma pairsUnion (H : ℕ) (f g : X → X → Bool) (xs : List X) :
    (pairsC H f xs || pairsC H g xs) = pairsC H (fun a b => f a b || g a b) xs := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [pairsCStep]
    rw [disj_shuffle,scanUnion,ih]
    simp only [combineChoice,Bool.or_self]
def binaryNode (P : Bool → Bool) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (binaryPair P (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (binaryPair P (f1 h)) xs) (go (binaryPair P (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
lemma binaryNode_all (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W)
    (go : (X → X → Bool) → List X → Bool) :
    binaryNode (fun _ => true) f d l m g e n z v go = node f d l m g e n z v go := by
  have eq (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) :
      binaryPair (fun _ => true) h = pair h := funext₂ (binaryPair_all h)
  simp only [binaryNode,node,eq]
lemma binaryNode_union {U A B : Bool → Bool} (u : ∀ d, U d = (A d || B d))
    (f : ℕ → List W → Bool) (d : Bool) (l m g e n z H : ℕ) (v : List W) :
    (binaryNode A f d l m g e n z v (fun h xs => pairsC H h (fs xs)) ||
     binaryNode B f d l m g e n z v (fun h xs => pairsC H h (fs xs))) =
     binaryNode U f d l m g e n z v (fun h xs => pairsC H h (fs xs)) := by
  simp only [binaryNode,combineChoice,pairsUnion,binaryPair_union u]
def binaryTop (P : Bool → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (binaryNode P (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def binaryStart (P : Bool → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => binaryTop P l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def binaryCheck (P : Bool → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun cuts => (fun g => (fun B => (fun p =>
    frc (avl cuts m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => binaryStart P l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma binaryTop_all (l m g K H ph k t z : ℕ) (v : List W) :
    binaryTop (fun _ => true) l m g K H ph k t z v = topC l m g K H ph k t z v := by
  simp only [binaryTop,topC,binaryNode_all]
lemma orFlag (x a b : Bool) :
    (Bool.rec (motive := fun _ => Bool) x true a || Bool.rec (motive := fun _ => Bool) x true b) =
    Bool.rec (motive := fun _ => Bool) x true (a||b) := by cases a <;> cases b <;> cases x <;> rfl
lemma binaryTop_union {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w))
    (l m g K H ph k t z : ℕ) (v : List W) :
    (binaryTop A l m g K H ph k t z v || binaryTop B l m g K H ph k t z v) =
    binaryTop U l m g K H ph k t z v := by
  simp only [binaryTop,combineChoice,testUnion,Bool.or_self,orFlag,binaryNode_union h]
lemma binaryStart_all (l m g B K t p H ph : ℕ) (v : List W) :
    binaryStart (fun _ => true) l m g B K t p H ph v = startv l m g B K t p H ph v := by
  simp only [binaryStart,startv,binaryTop_all]
lemma binaryStart_union {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w))
    (l m g b K t p H ph : ℕ) (v : List W) :
    (binaryStart A l m g b K t p H ph v || binaryStart B l m g b K t p H ph v) =
    binaryStart U l m g b K t p H ph v := by
  simp only [binaryStart,child,st_eq,combineChoice,Bool.or_self,binaryTop_union h]
lemma binaryCheck_all (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    binaryCheck (fun _ => true) E Q Z K t H ph = chk E Q Z K t H ph := by
  simp only [binaryCheck,chk,frc_eq,st_eq,binaryStart_all]
lemma binaryCheck_union {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w))
    (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    (binaryCheck A E Q Z K t H ph || binaryCheck B E Q Z K t H ph) =
    binaryCheck U E Q Z K t H ph := by
  simp only [binaryCheck,frc_eq,st_eq,subUnion,binaryStart_union h]
lemma binaryJoin {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (ha : binaryCheck (!·) E Q Z K t H ph = false)
    (ho : binaryCheck id E Q Z K t H ph = false) :
    chk E Q Z K t H ph = false := by
  have both (x : Bool) : true = ((!x) || id x) := by cases x <;> rfl
  rw [←binaryCheck_all,←binaryCheck_union both,ha,ho]; rfl

end binaryPartitions
end BinarySplit

namespace ExactUnarySplit
noncomputable section unaryPartitions
def unaryCase (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v : List W) (a : W) : Bool := (Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))
lemma choiceFold {α} (P : α → Bool) (xs : List α) :
    List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec ih true (P a)) xs = xs.any P := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change Bool.rec _ true (P a) = (P a || xs.any P); rw [ih]; cases P a <;> rfl
lemma unaryAny (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) :
    nots f m g e n z q v r = r.any (unaryCase f m g e n z q v) := choiceFold _ _
lemma unarySplit {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) :
    nots f m g e n z q v (r.filter U) =
    (nots f m g e n z q v (r.filter A) || nots f m g e n z q v (r.filter B)) := by
  apply Bool.eq_iff_iff.2
  simp only [unaryAny,List.any_eq_true,List.mem_filter,Bool.or_eq_true]
  constructor
  · rintro ⟨w,⟨hm,hu⟩,hp⟩
    rw [h,Bool.or_eq_true] at hu
    exact hu.elim (fun ha => Or.inl ⟨w,⟨hm,ha⟩,hp⟩) (fun hb => Or.inr ⟨w,⟨hm,hb⟩,hp⟩)
  · rintro (⟨w,⟨hw,ha⟩,hp⟩ | ⟨w,⟨hw,hb⟩,hp⟩)
    · exact ⟨w,⟨hw,by simp [h,ha]⟩,hp⟩
    · exact ⟨w,⟨hw,by simp [h,hb]⟩,hp⟩

lemma combineChoice (flag a b c d : Bool) :
    (Bool.rec (motive := fun _ => Bool) a b flag || Bool.rec (motive := fun _ => Bool) c d flag) =
    Bool.rec (motive := fun _ => Bool) (a||c) (b||d) flag := by cases flag <;> rfl
lemma testUnion (d : Bool) (l e : Nat) (v : List W) (F G : Nat → Bool) :
    (tst d l e v F || tst d l e v G) = tst d l e v (fun y => F y || G y) := by
  simp only [tst,tstCore,combineChoice,Bool.or_self]
def sliceMove (U : W → Bool) (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v (v.filter U))) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
lemma sliceMove_all (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) :
    sliceMove (fun _ => true) F l m g k t z v y = mv F l m g k t z v y := by
  simp only [sliceMove,mv,List.filter_true]
lemma sliceMove_union {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) :
    (sliceMove A F l m g k t z v y || sliceMove B F l m g k t z v y) =
    sliceMove U F l m g k t z v y := by
  cases t <;> simp only [sliceMove,prd,combineChoice,Bool.or_self,←unarySplit h] <;> rfl
def sliceTop (U : W → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (sliceMove U (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def sliceStart (U : W → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => sliceTop U l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
lemma sliceTop_all (l m g K H ph k t z : ℕ) (v : List W) :
    sliceTop (fun _ => true) l m g K H ph k t z v = topC l m g K H ph k t z v := by
  simp only [sliceTop,topC,sliceMove_all]
lemma sliceTop_union {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (l m g K H ph k t z : ℕ) (v : List W) :
    (sliceTop A l m g K H ph k t z v || sliceTop B l m g K H ph k t z v) =
    sliceTop U l m g K H ph k t z v := by
  simp only [sliceTop,combineChoice,testUnion,Bool.or_self,sliceMove_union h]
lemma sliceStart_all (l m g B K t p H ph : ℕ) (v : List W) :
    sliceStart (fun _ => true) l m g B K t p H ph v = startv l m g B K t p H ph v := by
  simp only [sliceStart,startv,sliceTop_all]
lemma sliceStart_union {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (l m g b K t p H ph : ℕ) (v : List W) :
    (sliceStart A l m g b K t p H ph v || sliceStart B l m g b K t p H ph v) =
    sliceStart U l m g b K t p H ph v := by
  simp only [sliceStart,child,st_eq,combineChoice,Bool.or_self,sliceTop_union h]
lemma sub_step (d : Bool) (l c : ℕ) (w : W) (v : List W) (h : List W → Bool) :
    anySub d l (w :: v) c h =
      (anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) ||
      (Nat.beq (Nat.lor c (cov d l v)) l && anySub d l v c h)) := by
  change Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l))
    true (anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r))) = _
  cases e : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) <;>
    cases f : Nat.beq (Nat.lor c (cov d l v)) l <;> rfl
lemma or_and_merge (a b c d e : Bool) :
    ((a || (e && b)) || (c || (e && d))) = ((a || c) || (e && (b || d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
lemma subUnion (d : Bool) (l : ℕ) (v : List W) : ∀ c (F G : List W → Bool),
    (anySub d l v c F || anySub d l v c G) =
    anySub d l v c (fun r => F r || G r) := by
  induction v with
  | nil => intro c F G; rfl
  | cons w r ih =>
    intro c F G
    simp only [sub_step,or_and_merge,ih]

noncomputable def sliceCheck (U : W → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => sliceStart U l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma sliceCheck_all (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    sliceCheck (fun _ => true) E Q Z K t H ph = chk E Q Z K t H ph := by
  simp only [sliceCheck,chk,frc_eq,st_eq,sliceStart_all]
lemma sliceCheck_union {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    (sliceCheck A E Q Z K t H ph || sliceCheck B E Q Z K t H ph) =
    sliceCheck U E Q Z K t H ph := by
  simp only [sliceCheck,frc_eq,st_eq,subUnion,sliceStart_union h]
def unaryCode (w : W) := (w.s % 131) % 6
def unaryBucket (k : ℕ) (w : W) : Bool := (unaryCode w == k)
lemma sliceJoin {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (hA : sliceCheck A E Q Z K t H ph = false) (hB : sliceCheck B E Q Z K t H ph = false) :
    sliceCheck U E Q Z K t H ph = false := by rw [←sliceCheck_union h,hA,hB]; rfl
lemma allUnaryBuckets (w : W) : true = ((unaryBucket 0 w || (unaryBucket 1 w || unaryBucket 2 w)) || (unaryBucket 3 w || (unaryBucket 4 w || unaryBucket 5 w))) := by
  have cap : unaryCode w < 6 := Nat.mod_lt _ (by decide)
  unfold unaryBucket
  generalize eq : unaryCode w = j at cap ⊢
  interval_cases j <;> decide

lemma unaryBucketsJoin {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h0 : sliceCheck (unaryBucket 0) E Q Z K t H ph = false)
    (h1 : sliceCheck (unaryBucket 1) E Q Z K t H ph = false)
    (h2 : sliceCheck (unaryBucket 2) E Q Z K t H ph = false)
    (h3 : sliceCheck (unaryBucket 3) E Q Z K t H ph = false)
    (h4 : sliceCheck (unaryBucket 4) E Q Z K t H ph = false)
    (h5 : sliceCheck (unaryBucket 5) E Q Z K t H ph = false) :
    chk E Q Z K t H ph = false := by
  rw [←sliceCheck_all]
  exact sliceJoin allUnaryBuckets
    (sliceJoin (fun _ => rfl) h0 (sliceJoin (fun _ => rfl) h1 h2))
    (sliceJoin (fun _ => rfl) h3 (sliceJoin (fun _ => rfl) h4 h5))

end unaryPartitions
end ExactUnarySplit

namespace RetentionSplit
noncomputable section retentionPartitions

lemma recFalse (a b : Bool) : Bool.rec (motive := fun _ => Bool) false a b = (b && a) := by
  cases b <;> rfl

lemma orAssoc (a b c : Bool) : ((a || b) || c) = (a || (b || c)) := by
  cases a <;> rfl

lemma andOr (a b c : Bool) : (a && (b || c)) = ((a && b) || (a && c)) := by
  cases a <;> rfl

def kidsWith (R : Fin 4 → Bool)
    (c : ((List W → Bool) → Bool) → Nat → Bool)
    (e n z x y a b : Nat) (oa ob : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  ((R 0 && (oa && (ob && c (fun h => mk (fun r => rm a b r h)) z))) ||
   (R 1 && (Nat.ble (Nat.succ n) e && (ob &&
     c (fun h => mk (fun r => rm b b r h)) (Nat.sub z x))))) ||
  ((R 2 && (Nat.ble (Nat.succ n) e && (oa &&
     c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)))) ||
   (R 3 && (Nat.ble (Nat.succ (Nat.succ n)) e && c mk (Nat.sub (Nat.sub z x) y))))

lemma kidsWith_all (c : ((List W → Bool) → Bool) → Nat → Bool)
    (e n z x y a b : Nat) (oa ob : Bool) (mk : (List W → Bool) → Bool) :
    kidsWith (fun _ => true) c e n z x y a b oa ob mk = kids c e n z x y a b oa ob mk := by
  simp only [kidsWith,kids,Bool.true_and,BinarySplit.choose_true,recFalse]
  cases h : Nat.ble (Nat.succ n) e <;> simp [h,orAssoc]

lemma kidsWith_union {U A B : Fin 4 → Bool} (u : ∀ r, U r = (A r || B r))
    (c : ((List W → Bool) → Bool) → Nat → Bool)
    (e n z x y a b : Nat) (oa ob : Bool) (mk : (List W → Bool) → Bool) :
    (kidsWith A c e n z x y a b oa ob mk || kidsWith B c e n z x y a b oa ob mk) =
      kidsWith U c e n z x y a b oa ob mk := by
  unfold kidsWith
  rw [BinarySplit.disj_shuffle]
  simp only [BinarySplit.bool_dist4,←u]

def midWith (R : Fin 4 → Bool) (f : Nat → List W → Bool)
    (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z =>
      kidsWith R (child f g) e n z a.c c.c a.s c.s
        (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)

lemma midWith_all (f : Nat → List W → Bool)
    (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) :
    midWith (fun _ => true) f m g e n z v a c da dc s x y =
      mid f m g e n z v a c da dc s x y := by
  simp only [midWith,mid,kidsWith_all]

lemma midWith_union {U A B : Fin 4 → Bool} (u : ∀ r, U r = (A r || B r))
    (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W)
    (a c : W) (da dc s x y : Nat) :
    (midWith A f m g e n z v a c da dc s x y ||
      midWith B f m g e n z v a c da dc s x y) =
      midWith U f m g e n z v a c da dc s x y := by
  simp only [midWith,st_eq,BinarySplit.combineChoice,Bool.or_self,kidsWith_union u]

lemma pairScan_union
    {hU hA hB : W → W → Nat → Nat → Nat → Nat → Nat → Bool}
    (h : ∀ a c da dc s x y,
      hU a c da dc s x y = (hA a c da dc s x y || hB a c da dc s x y))
    (P : Bool → Bool) (H : Nat) (xs : List X) :
    (pairsC H (BinarySplit.binaryPair P hA) xs ||
      pairsC H (BinarySplit.binaryPair P hB) xs) =
      pairsC H (BinarySplit.binaryPair P hU) xs := by
  rw [BinarySplit.pairsUnion]
  apply congrArg (fun fn => pairsC H fn xs)
  funext a c
  simp only [BinarySplit.binaryPair,h,andOr]
  exact BinarySplit.disj_shuffle _ _ _ _

def nodeWith (R : Fin 4 → Bool) (P : Bool → Bool)
    (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W)
    (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool)
    (go (BinarySplit.binaryPair P (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool)
      (go (BinarySplit.binaryPair P (f1 h)) xs)
      (go (BinarySplit.binaryPair P (f2 h)) xs) (Nat.ble (Nat.succ n) e))
    (Nat.ble n e)) (mkX d l (wst d l v) v))
    (midWith R f m g e (Nat.pred n) z v)

lemma nodeWith_all (P : Bool → Bool) (f : Nat → List W → Bool)
    (d : Bool) (l m g e n z : Nat) (v : List W)
    (go : (X → X → Bool) → List X → Bool) :
    nodeWith (fun _ => true) P f d l m g e n z v go =
      BinarySplit.binaryNode P f d l m g e n z v go := by
  have hm : midWith (fun _ => true) f m g e (Nat.pred n) z v =
      mid f m g e (Nat.pred n) z v := by
    funext a c da dc s x y
    exact midWith_all f m g e (Nat.pred n) z v a c da dc s x y
  simp only [nodeWith,BinarySplit.binaryNode,hm]

lemma nodeWith_union {U A B : Fin 4 → Bool} (u : ∀ r, U r = (A r || B r))
    (P : Bool → Bool) (f : Nat → List W → Bool)
    (d : Bool) (l m g e n z H : Nat) (v : List W) :
    (nodeWith A P f d l m g e n z v (fun h xs => pairsC H h (fs xs)) ||
      nodeWith B P f d l m g e n z v (fun h xs => pairsC H h (fs xs))) =
      nodeWith U P f d l m g e n z v (fun h xs => pairsC H h (fs xs)) := by
  cases hn : Nat.ble n e <;> cases hn1 : Nat.ble (Nat.succ n) e <;>
    simp only [nodeWith,hn,hn1]
  all_goals
    apply pairScan_union
    intro a c da dc s x y
    simp only [f0,f1,f2,BinarySplit.combineChoice,Bool.or_self,midWith_union u]

def topWith (R : Fin 4 → Bool) (P : Bool → Bool)
    (l m g K H ph k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
        (nodeWith R P (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g
          (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs)))))
    true (Nat.ble v.length 1)

lemma topWith_all (P : Bool → Bool) (l m g K H ph k t z : Nat) (v : List W) :
    topWith (fun _ => true) P l m g K H ph k t z v =
      BinarySplit.binaryTop P l m g K H ph k t z v := by
  simp only [topWith,BinarySplit.binaryTop,nodeWith_all]

lemma topWith_union {U A B : Fin 4 → Bool} (u : ∀ r, U r = (A r || B r))
    (P : Bool → Bool) (l m g K H ph k t z : Nat) (v : List W) :
    (topWith A P l m g K H ph k t z v || topWith B P l m g K H ph k t z v) =
      topWith U P l m g K H ph k t z v := by
  simp only [topWith,BinarySplit.combineChoice,BinarySplit.testUnion,
    Bool.or_self,BinarySplit.orFlag,nodeWith_union u]

def startWith (R : Fin 4 → Bool) (P : Bool → Bool)
    (l m g B K t p H ph : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (child (fun z r => topWith R P l m g K H ph K t z r) g
        (fun h => h v) (Nat.sub B (sumc v)))
      (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

lemma startWith_all (P : Bool → Bool) (l m g B K t p H ph : Nat) (v : List W) :
    startWith (fun _ => true) P l m g B K t p H ph v =
      BinarySplit.binaryStart P l m g B K t p H ph v := by
  simp only [startWith,BinarySplit.binaryStart,topWith_all]

lemma startWith_union {U A B : Fin 4 → Bool} (u : ∀ r, U r = (A r || B r))
    (P : Bool → Bool) (l m g b K t p H ph : Nat) (v : List W) :
    (startWith A P l m g b K t p H ph v || startWith B P l m g b K t p H ph v) =
      startWith U P l m g b K t p H ph v := by
  simp only [startWith,child,st_eq,BinarySplit.combineChoice,Bool.or_self,topWith_union u]

def check (R : Fin 4 → Bool) (P : Bool → Bool)
    (E Q : List (Nat × Nat)) (Z K t H ph : Nat) : Bool :=
  (fun l => (fun m => (fun cuts => (fun g => (fun B => (fun p =>
    frc (avl cuts m (rawL E)) (fun v =>
      st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
        anySub (pos t) l v 0 (fun r => startWith R P l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2))))
    (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

lemma check_all (P : Bool → Bool) (E Q : List (Nat × Nat)) (Z K t H ph : Nat) :
    check (fun _ => true) P E Q Z K t H ph = BinarySplit.binaryCheck P E Q Z K t H ph := by
  simp only [check,BinarySplit.binaryCheck,frc_eq,st_eq,startWith_all]

lemma check_union {U A B : Fin 4 → Bool} (u : ∀ r, U r = (A r || B r))
    (P : Bool → Bool) (E Q : List (Nat × Nat)) (Z K t H ph : Nat) :
    (check A P E Q Z K t H ph || check B P E Q Z K t H ph) =
      check U P E Q Z K t H ph := by
  simp only [check,frc_eq,st_eq,BinarySplit.subUnion,startWith_union u]

lemma join {U A B : Fin 4 → Bool} (u : ∀ r, U r = (A r || B r))
    {P : Bool → Bool} {E Q : List (Nat × Nat)} {Z K t H ph : Nat}
    (hA : check A P E Q Z K t H ph = false)
    (hB : check B P E Q Z K t H ph = false) : check U P E Q Z K t H ph = false := by
  rw [←check_union u,hA,hB]
  rfl

def bucket (k : Fin 4) (r : Fin 4) : Bool := r == k

lemma allBuckets : ∀ r : Fin 4,
    true = ((bucket 0 r || bucket 1 r) || (bucket 2 r || bucket 3 r)) := by
  decide

lemma bucketsJoin {P : Bool → Bool} {E Q : List (Nat × Nat)} {Z K t H ph : Nat}
    (h0 : check (bucket 0) P E Q Z K t H ph = false)
    (h1 : check (bucket 1) P E Q Z K t H ph = false)
    (h2 : check (bucket 2) P E Q Z K t H ph = false)
    (h3 : check (bucket 3) P E Q Z K t H ph = false) :
    BinarySplit.binaryCheck P E Q Z K t H ph = false := by
  rw [←check_all]
  exact join allBuckets (join (fun _ => rfl) h0 h1) (join (fun _ => rfl) h2 h3)

end retentionPartitions
end RetentionSplit

namespace SecondStep
noncomputable section secondPartitions

def binaryHead (R : Fin 4 → Bool) (P : Bool → Bool)
    (l m g K fuel H k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      RetentionSplit.nodeWith R P (look1 l m g K fuel (Nat.sub k 1) t)
        (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v
        (fun h xs => pairsC H h (fs xs)))) true (Nat.ble v.length 1)

def moveHead (l m g K k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v
      (fun y => mv (look l m g K) l m g k t z v y)) true (Nat.ble v.length 1)

lemma pairsC_all {H : Nat} (all : ∀ x, hb H x = true)
    (h : X → X → Bool) (xs : List X) : pairsC H h xs = pairs h xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change Bool.rec (motive := fun _ => Bool) (pairsC H h xs) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x)
        (hb H (Nat.add a.s x.s))) xs) = _
    simp only [all, ih]
    rfl

lemma look1_succ {H : Nat} (all : ∀ x, hb H x = true)
    (l m g K fuel k t z : Nat) (v : List W) :
    look1 l m g K (fuel + 1) k t z v =
      (binaryHead (fun _ => true) (fun _ => true) l m g K fuel H k t z v ||
        moveHead l m g K k t z v) := by
  simp only [binaryHead, moveHead, BinarySplit.combineChoice, BinarySplit.testUnion,
    Bool.or_self, RetentionSplit.nodeWith_all, BinarySplit.binaryNode_all,
    pairsC_all all]
  change Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (Nat.sub k 1) t) (pos t) l m g
          (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1) = _
  simp only [BinarySplit.choose_true]
  rfl

lemma retention_union {U A B : Fin 4 → Bool}
    (u : ∀ r, U r = (A r || B r)) (P : Bool → Bool)
    (l m g K fuel H k t z : Nat) (v : List W) :
    (binaryHead A P l m g K fuel H k t z v ||
      binaryHead B P l m g K fuel H k t z v) =
      binaryHead U P l m g K fuel H k t z v := by
  simp only [binaryHead, BinarySplit.combineChoice, BinarySplit.testUnion,
    Bool.or_self, RetentionSplit.nodeWith_union u]

lemma retentionJoin {U A B : Fin 4 → Bool}
    (u : ∀ r, U r = (A r || B r)) {P : Bool → Bool}
    {l m g K fuel H k t z : Nat} {v : List W}
    (ha : binaryHead A P l m g K fuel H k t z v = false)
    (hb : binaryHead B P l m g K fuel H k t z v = false) :
    binaryHead U P l m g K fuel H k t z v = false := by
  rw [←retention_union u, ha, hb]; rfl

lemma retentionBucketsJoin {P : Bool → Bool}
    {l m g K fuel H k t z : Nat} {v : List W}
    (h0 : binaryHead (RetentionSplit.bucket 0) P l m g K fuel H k t z v = false)
    (h1 : binaryHead (RetentionSplit.bucket 1) P l m g K fuel H k t z v = false)
    (h2 : binaryHead (RetentionSplit.bucket 2) P l m g K fuel H k t z v = false)
    (h3 : binaryHead (RetentionSplit.bucket 3) P l m g K fuel H k t z v = false) :
    binaryHead (fun _ => true) P l m g K fuel H k t z v = false := by
  exact retentionJoin RetentionSplit.allBuckets
    (retentionJoin (fun _ => rfl) h0 h1) (retentionJoin (fun _ => rfl) h2 h3)

lemma operation_union {U A B : Bool → Bool}
    (u : ∀ d, U d = (A d || B d))
    (l m g K fuel H k t z : Nat) (v : List W) :
    (binaryHead (fun _ => true) A l m g K fuel H k t z v ||
      binaryHead (fun _ => true) B l m g K fuel H k t z v) =
      binaryHead (fun _ => true) U l m g K fuel H k t z v := by
  simp only [binaryHead, RetentionSplit.nodeWith_all, BinarySplit.combineChoice,
    BinarySplit.testUnion, Bool.or_self, BinarySplit.binaryNode_union u]

lemma operationJoin {l m g K fuel H k t z : Nat} {v : List W}
    (ha : binaryHead (fun _ => true) (!·) l m g K fuel H k t z v = false)
    (ho : binaryHead (fun _ => true) id l m g K fuel H k t z v = false) :
    binaryHead (fun _ => true) (fun _ => true) l m g K fuel H k t z v = false := by
  have all (d : Bool) : true = ((!d) || id d) := by cases d <;> rfl
  rw [←operation_union all, ha, ho]; rfl

lemma pairsC_union {U A B : Nat}
    (u : ∀ x, hb U x = (hb A x || hb B x)) (h : X → X → Bool) (xs : List X) :
    (pairsC A h xs || pairsC B h xs) = pairsC U h xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [BinarySplit.pairsCStep]
    rw [BinarySplit.disj_shuffle, BinarySplit.scanUnion, ih]
    have select (b c d : Bool) :
        (Bool.rec (motive := fun _ => Bool) false d b ||
          Bool.rec (motive := fun _ => Bool) false d c) =
          Bool.rec (motive := fun _ => Bool) false d (b || c) := by
      cases b <;> cases c <;> cases d <;> rfl
    simp only [u, select]

lemma hash_union {U A B : Nat}
    (u : ∀ x, hb U x = (hb A x || hb B x)) (R : Fin 4 → Bool) (P : Bool → Bool)
    (l m g K fuel k t z : Nat) (v : List W) :
    (binaryHead R P l m g K fuel A k t z v ||
      binaryHead R P l m g K fuel B k t z v) =
      binaryHead R P l m g K fuel U k t z v := by
  simp only [binaryHead, BinarySplit.combineChoice, BinarySplit.testUnion, Bool.or_self]
  congr 2
  funext y
  simp only [RetentionSplit.nodeWith, BinarySplit.combineChoice, pairsC_union u]

lemma hashJoin {U A B : Nat}
    (u : ∀ x, hb U x = (hb A x || hb B x)) {R : Fin 4 → Bool} {P : Bool → Bool}
    {l m g K fuel k t z : Nat} {v : List W}
    (ha : binaryHead R P l m g K fuel A k t z v = false)
    (hb : binaryHead R P l m g K fuel B k t z v = false) :
    binaryHead R P l m g K fuel U k t z v = false := by
  rw [←hash_union u, ha, hb]; rfl

lemma hash_union_mod {U A B : Nat}
    (u : ∀ r < MM, hb U r = (hb A r || hb B r)) (x : Nat) :
    hb U x = (hb A x || hb B x) := by
  rw [hb_mod U x, hb_mod A x, hb_mod B x]
  exact u _ (Nat.mod_lt _ (by decide))

lemma fullHash (x : Nat) : hb FF x = true := by
  rw [hb_mod]
  have bound : x % MM < 33 := Nat.mod_lt _ (by decide)
  generalize x % MM = r at bound ⊢
  interval_cases r <;> decide

lemma look1Join {H l m g K fuel k t z : Nat} {v : List W}
    (all : ∀ x, hb H x = true)
    (hb : binaryHead (fun _ => true) (fun _ => true) l m g K fuel H k t z v = false)
    (hm : moveHead l m g K k t z v = false) :
    look1 l m g K (fuel + 1) k t z v = false := by
  rw [look1_succ all, hb, hm]; rfl

lemma look1FullJoin {l m g K fuel k t z : Nat} {v : List W}
    (hb : binaryHead (fun _ => true) (fun _ => true) l m g K fuel FF k t z v = false)
    (hm : moveHead l m g K k t z v = false) :
    look1 l m g K (fuel + 1) k t z v = false :=
  look1Join fullHash hb hm

end secondPartitions
end SecondStep

namespace CallbackLow
noncomputable section lowerCallbacks

def linear (mk : (List W → Bool) → Bool) : Prop :=
  ∀ F G, (mk F || mk G) = mk (fun r => F r || G r)

lemma rm_linear (x y : Nat) (v : List W) : linear (rm x y v) := by
  induction v with
  | nil => intro F G; rfl
  | cons w v ih =>
    intro F G
    unfold linear at ih
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => F (w :: r)))
        (rm x y v F) (Nat.beq w.s y)) (rm x y v F) (Nat.beq w.s x) ||
      Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => G (w :: r)))
        (rm x y v G) (Nat.beq w.s y)) (rm x y v G) (Nat.beq w.s x)) = _
    simp only [BinarySplit.combineChoice, ih]
    rfl

lemma rm_union (x y : Nat) (v : List W) (F G : List W → Bool) :
    (rm x y v F || rm x y v G) = rm x y v (fun r => F r || G r) :=
  rm_linear x y v F G

lemma ins_linear (o : W) (v : List W) : linear (ins o v) := by
  induction v with
  | nil => intro F G; rfl
  | cons w v ih =>
    intro F G
    unfold linear at ih
    change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => F (w :: r)))
      (Bool.rec (motive := fun _ => Bool) (F (o :: w :: v)) false (Nat.beq o.s w.s))
      (Nat.ble w.s o.s) ||
      Bool.rec (motive := fun _ => Bool) (ins o v (fun r => G (w :: r)))
      (Bool.rec (motive := fun _ => Bool) (G (o :: w :: v)) false (Nat.beq o.s w.s))
      (Nat.ble w.s o.s)) = _
    simp only [BinarySplit.combineChoice, Bool.or_self, ih]
    rfl

lemma ins_union (o : W) (v : List W) (F G : List W → Bool) :
    (ins o v F || ins o v G) = ins o v (fun r => F r || G r) :=
  ins_linear o v F G

lemma child_union (F G : Nat → List W → Bool) (g : Nat)
    (mk : (List W → Bool) → Bool) (hmk : linear mk) (z : Nat) :
    (child F g mk z || child G g mk z) =
      child (fun z r => F z r || G z r) g mk z := by
  unfold linear at hmk
  simp only [child, st_eq, BinarySplit.combineChoice, Bool.or_self, hmk]

lemma put_linear (m s x y : Nat) (v : List W) : linear (put m s x y v) := by
  intro F G
  simp only [put, st_eq, BinarySplit.combineChoice, Bool.or_self, ins_union]

lemma put_union (m s x y : Nat) (v : List W) (F G : List W → Bool) :
    (put m s x y v F || put m s x y v G) = put m s x y v (fun r => F r || G r) :=
  put_linear m s x y v F G

lemma linear_rm_comp (mk : (List W → Bool) → Bool) (hmk : linear mk) (a b : Nat) :
    linear (fun h => mk (fun r => rm a b r h)) := by
  intro F G
  rw [hmk]
  simp only [rm_union]

lemma kids_union (F G : Nat → List W → Bool) (g : Nat)
    (e n z x y a b : Nat) (oa ob : Bool)
    (mk : (List W → Bool) → Bool) (hmk : linear mk) :
    (kids (child F g) e n z x y a b oa ob mk ||
      kids (child G g) e n z x y a b oa ob mk) =
      kids (child (fun z r => F z r || G z r) g) e n z x y a b oa ob mk := by
  rw [←RetentionSplit.kidsWith_all, ←RetentionSplit.kidsWith_all,
    ←RetentionSplit.kidsWith_all]
  simp only [RetentionSplit.kidsWith, Bool.true_and,
    ←child_union F G g mk hmk,
    ←child_union F G g _ (linear_rm_comp mk hmk a b),
    ←child_union F G g _ (linear_rm_comp mk hmk b b),
    ←child_union F G g _ (linear_rm_comp mk hmk a a),
    RetentionSplit.andOr]
  ac_rfl

lemma mid_union (F G : Nat → List W → Bool)
    (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) :
    (mid F m g e n z v a c da dc s x y ||
      mid G m g e n z v a c da dc s x y) =
      mid (fun z r => F z r || G z r) m g e n z v a c da dc s x y := by
  simp only [mid, st_eq, BinarySplit.combineChoice, Bool.or_self,
    kids_union F G g _ _ _ _ _ _ _ _ _ _ (put_linear m s x y v)]

lemma pair_callback_union
    (F G : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) :
    (pair F a c || pair G a c) = pair (fun a c da dc s x y =>
      F a c da dc s x y || G a c da dc s x y) a c := by
  rw [←BinarySplit.binaryPair_all, ←BinarySplit.binaryPair_all,
    ←BinarySplit.binaryPair_all]
  simp only [BinarySplit.binaryPair, Bool.true_and]
  exact BinarySplit.disj_shuffle _ _ _ _

lemma node_union (F G : Nat → List W → Bool) (d : Bool)
    (l m g e n z : Nat) (v : List W)
    (go : (X → X → Bool) → List X → Bool)
    (hgo : ∀ F G xs, (go F xs || go G xs) = go (fun a c => F a c || G a c) xs) :
    (node F d l m g e n z v go || node G d l m g e n z v go) =
      node (fun z r => F z r || G z r) d l m g e n z v go := by
  simp only [node, BinarySplit.combineChoice, hgo, pair_callback_union]
  have h0 : (fun a c da dc s x y =>
      f0 (mid F m g e (Nat.pred n) z v) a c da dc s x y ||
      f0 (mid G m g e (Nat.pred n) z v) a c da dc s x y) =
      f0 (mid (fun z r => F z r || G z r) m g e (Nat.pred n) z v) := by
    funext a c da dc s x y
    simp only [f0, BinarySplit.combineChoice, Bool.or_self, mid_union]
  have h1 : (fun a c da dc s x y =>
      f1 (mid F m g e (Nat.pred n) z v) a c da dc s x y ||
      f1 (mid G m g e (Nat.pred n) z v) a c da dc s x y) =
      f1 (mid (fun z r => F z r || G z r) m g e (Nat.pred n) z v) := by
    funext a c da dc s x y
    simp only [f1, BinarySplit.combineChoice, Bool.or_self, mid_union]
  have h2 : (fun a c da dc s x y =>
      f2 (mid F m g e (Nat.pred n) z v) a c da dc s x y ||
      f2 (mid G m g e (Nat.pred n) z v) a c da dc s x y) =
      f2 (mid (fun z r => F z r || G z r) m g e (Nat.pred n) z v) := by
    funext a c da dc s x y
    exact mid_union F G m g e (Nat.pred n) z v a c da dc s x y
  rw [h0, h1, h2]

lemma pairs_union (F G : X → X → Bool) (xs : List X) :
    (pairs F xs || pairs G xs) = pairs (fun a c => F a c || G a c) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs F xs) true (scan (F a) xs) ||
      Bool.rec (motive := fun _ => Bool) (pairs G xs) true (scan (G a) xs)) =
      Bool.rec (motive := fun _ => Bool) (pairs (fun a c => F a c || G a c) xs)
        true (scan (fun c => F a c || G a c) xs)
    simp only [BinarySplit.choose_true]
    rw [BinarySplit.disj_shuffle, BinarySplit.scanUnion, ih]

lemma pairsN_union (F G : X → X → Bool) (xs : List X) :
    (pairsN F xs || pairsN G xs) = pairsN (fun a c => F a c || G a c) xs := by
  simp only [pairsN, BinarySplit.choose_true]
  rw [BinarySplit.disj_shuffle, pairs_union, BinarySplit.scanUnion]
  simp only [BinarySplit.scanUnion]

lemma pairsP_union (q : Nat) (F G : X → X → Bool) (xs : List X) :
    (pairsP q F xs || pairsP q G xs) = pairsP q (fun a c => F a c || G a c) xs := by
  simp only [pairsP, BinarySplit.scanUnion, BinarySplit.combineChoice, Bool.or_self]

lemma pairsQ_union (q q' : Nat) (F G : X → X → Bool) (xs : List X) :
    (pairsQ q q' F xs || pairsQ q q' G xs) =
      pairsQ q q' (fun a c => F a c || G a c) xs := by
  simp only [pairsQ, BinarySplit.scanUnion, BinarySplit.combineChoice, Bool.or_self]

end lowerCallbacks
end CallbackLow

namespace CallbackMove
noncomputable section unaryCallbacks

lemma nots_union_of
    (rmUnion : ∀ (x y : Nat) (v : List W) (F G : List W → Bool),
      (rm x y v F || rm x y v G) = rm x y v (fun r => F r || G r))
    (insUnion : ∀ (o : W) (v : List W) (F G : List W → Bool),
      (ins o v F || ins o v G) = ins o v (fun r => F r || G r))
    (F G : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) :
    (nots F m g e n z q v r || nots G m g e n z q v r) =
      nots (fun s z v => F s z v || G s z v) m g e n z q v r := by
  have childRm (f h : Nat → List W → Bool) (x y z : Nat) (v : List W) :
      (child f g (rm x y v) z || child h g (rm x y v) z) =
        child (fun z v => f z v || h z v) g (rm x y v) z := by
    simp only [child, st_eq, BinarySplit.combineChoice, Bool.or_self, rmUnion]
  have childValue (f h : Nat → List W → Bool) (z : Nat) (v : List W) :
      (child f g (fun h => h v) z || child h g (fun h => h v) z) =
        child (fun z v => f z v || h z v) g (fun h => h v) z := by
    simp only [child, st_eq, BinarySplit.combineChoice, Bool.or_self]
  have one (a : W) :
      (ExactUnarySplit.unaryCase F m g e n z q v a ||
        ExactUnarySplit.unaryCase G m g e n z q v a) =
        ExactUnarySplit.unaryCase (fun s z v => F s z v || G s z v) m g e n z q v a := by
    cases hq : Nat.beq (Nat.succ a.s) q with
    | true => simp only [ExactUnarySplit.unaryCase, hq]; rfl
    | false =>
      simp only [ExactUnarySplit.unaryCase, hq, st_eq]
      rw [insUnion]
      congr 1
      funext w
      simp only [BinarySplit.choose_true]
      rw [BinarySplit.disj_shuffle]
      simp only [BinarySplit.combineChoice, Bool.or_self, childRm, childValue]
  simp only [ExactUnarySplit.unaryAny]
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [List.any_cons]
    rw [BinarySplit.disj_shuffle, one, ih]

end unaryCallbacks
end CallbackMove

namespace CallbackMove
noncomputable section movePartitions

def moveF (F : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v
      (fun y => mv F l m g k t z v y)) true (Nat.ble v.length 1)

lemma moveF_eq (l m g K k t z : Nat) (v : List W) :
    moveF (look l m g K) l m g k t z v = SecondStep.moveHead l m g K k t z v := rfl

lemma prd_union (F G : Nat → Bool) (t : Nat) :
    (prd t F || prd t G) = prd t (fun s => F s || G s) := by
  cases t <;> rfl

lemma cv_union (d : Bool) (l : Nat) (v : List W) (a b : Bool) :
    (cv d l v a || cv d l v b) = cv d l v (a || b) := by
  simp only [cv, BinarySplit.combineChoice, Bool.or_self]

lemma sliceMove_union_of
    (notsUnion : ∀ (F G : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W),
      (nots F m g e n z q v r || nots G m g e n z q v r) =
      nots (fun s z v => F s z v || G s z v) m g e n z q v r)
    (nodeN : ∀ (F G : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W),
      (node F d l m g e n z v pairsN || node G d l m g e n z v pairsN) =
      node (fun z v => F z v || G z v) d l m g e n z v pairsN)
    (nodeP : ∀ (q : Nat) (F G : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W),
      (node F d l m g e n z v (pairsP q) || node G d l m g e n z v (pairsP q)) =
      node (fun z v => F z v || G z v) d l m g e n z v (pairsP q))
    (nodeQ : ∀ (q q' : Nat) (F G : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W),
      (node F d l m g e n z v (pairsQ q q') || node G d l m g e n z v (pairsQ q q')) =
      node (fun z v => F z v || G z v) d l m g e n z v (pairsQ q q'))
    (U : W → Bool) (F G : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) (y : Nat) :
    (ExactUnarySplit.sliceMove U F l m g k t z v y ||
      ExactUnarySplit.sliceMove U G l m g k t z v y) =
      ExactUnarySplit.sliceMove U (fun k t z v => F k t z v || G k t z v) l m g k t z v y := by
  simp only [ExactUnarySplit.sliceMove, BinarySplit.choose_true]
  rw [BinarySplit.disj_shuffle, nodeN, prd_union]
  congr 1
  apply congrArg (prd t)
  funext s
  rw [notsUnion]
  congr 1
  funext q z v
  rw [cv_union, BinarySplit.testUnion]
  congr 1
  apply congrArg (tst (pos s) l (k.sub s) v)
  funext y
  rw [BinarySplit.disj_shuffle, nodeP, prd_union]
  congr 1
  apply congrArg (prd s)
  funext s
  rw [notsUnion]
  congr 1
  funext q' z v
  rw [cv_union, BinarySplit.testUnion]
  congr 1
  apply congrArg (tst (pos s) l ((k.sub 1).sub s) v)
  funext y
  exact nodeQ q q' _ _ _ _ _ _ _ _ _ _

end movePartitions
end CallbackMove

namespace CallbackMove
noncomputable section callbackPartitions

lemma nots_union (F G : Nat → Nat → List W → Bool)
    (m g e n z q : Nat) (v r : List W) :
    (nots F m g e n z q v r || nots G m g e n z q v r) =
      nots (fun s z v => F s z v || G s z v) m g e n z q v r :=
  nots_union_of CallbackLow.rm_union CallbackLow.ins_union F G m g e n z q v r

lemma sliceMove_union (U : W → Bool) (F G : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) (y : Nat) :
    (ExactUnarySplit.sliceMove U F l m g k t z v y ||
      ExactUnarySplit.sliceMove U G l m g k t z v y) =
      ExactUnarySplit.sliceMove U (fun k t z v => F k t z v || G k t z v) l m g k t z v y := by
  exact sliceMove_union_of nots_union
    (fun F G d l m g e n z v =>
      CallbackLow.node_union F G d l m g e n z v pairsN CallbackLow.pairsN_union)
    (fun q F G d l m g e n z v =>
      CallbackLow.node_union F G d l m g e n z v (pairsP q) (CallbackLow.pairsP_union q))
    (fun q q' F G d l m g e n z v =>
      CallbackLow.node_union F G d l m g e n z v (pairsQ q q') (CallbackLow.pairsQ_union q q'))
    U F G l m g k t z v y

lemma mv_union (F G : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) (y : Nat) :
    (mv F l m g k t z v y || mv G l m g k t z v y) =
      mv (fun k t z v => F k t z v || G k t z v) l m g k t z v y := by
  simpa only [ExactUnarySplit.sliceMove_all] using
    sliceMove_union (fun _ => true) F G l m g k t z v y

lemma moveF_union (F G : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) :
    (moveF F l m g k t z v || moveF G l m g k t z v) =
      moveF (fun k t z v => F k t z v || G k t z v) l m g k t z v := by
  simp only [moveF, BinarySplit.combineChoice, BinarySplit.testUnion, Bool.or_self, mv_union]

def select (P F : Nat → Nat → Nat → List W → Bool)
    (k t z : Nat) (v : List W) : Bool := P k t z v && F k t z v

lemma select_union {U A B : Nat → Nat → Nat → List W → Bool}
    (u : ∀ k t z v, U k t z v = (A k t z v || B k t z v))
    (F : Nat → Nat → Nat → List W → Bool) :
    (fun k t z v => select A F k t z v || select B F k t z v) = select U F := by
  funext k t z v
  simp only [select, u]
  cases A k t z v <;> cases B k t z v <;> cases F k t z v <;> rfl

lemma select_all (F : Nat → Nat → Nat → List W → Bool) :
    select (fun _ _ _ _ => true) F = F := by
  funext k t z v
  exact Bool.true_and _

def moveSelected (P F : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) : Bool := moveF (select P F) l m g k t z v

def mvSelected (P F : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  mv (select P F) l m g k t z v y

def sliceSelected (U : W → Bool) (P F : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  ExactUnarySplit.sliceMove U (select P F) l m g k t z v y

lemma moveSelected_all (F : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) :
    moveSelected (fun _ _ _ _ => true) F l m g k t z v = moveF F l m g k t z v := by
  simp only [moveSelected, select_all]

lemma mvSelected_all (F : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) (y : Nat) :
    mvSelected (fun _ _ _ _ => true) F l m g k t z v y = mv F l m g k t z v y := by
  simp only [mvSelected, select_all]

lemma sliceSelected_all (U : W → Bool) (F : Nat → Nat → Nat → List W → Bool)
    (l m g k t z : Nat) (v : List W) (y : Nat) :
    sliceSelected U (fun _ _ _ _ => true) F l m g k t z v y =
      ExactUnarySplit.sliceMove U F l m g k t z v y := by
  simp only [sliceSelected, select_all]

lemma moveSelected_union {U A B : Nat → Nat → Nat → List W → Bool}
    (u : ∀ k t z v, U k t z v = (A k t z v || B k t z v))
    (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) :
    (moveSelected A F l m g k t z v || moveSelected B F l m g k t z v) =
      moveSelected U F l m g k t z v := by
  simp only [moveSelected, moveF_union, select_union u]

lemma mvSelected_union {U A B : Nat → Nat → Nat → List W → Bool}
    (u : ∀ k t z v, U k t z v = (A k t z v || B k t z v))
    (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) :
    (mvSelected A F l m g k t z v y || mvSelected B F l m g k t z v y) =
      mvSelected U F l m g k t z v y := by
  simp only [mvSelected, mv_union, select_union u]

lemma sliceSelected_union {U A B : Nat → Nat → Nat → List W → Bool}
    (u : ∀ k t z v, U k t z v = (A k t z v || B k t z v)) (N : W → Bool)
    (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) :
    (sliceSelected N A F l m g k t z v y || sliceSelected N B F l m g k t z v y) =
      sliceSelected N U F l m g k t z v y := by
  simp only [sliceSelected, sliceMove_union, select_union u]

lemma moveSelectedJoin {U A B F : Nat → Nat → Nat → List W → Bool}
    (u : ∀ k t z v, U k t z v = (A k t z v || B k t z v))
    {l m g k t z : Nat} {v : List W}
    (ha : moveSelected A F l m g k t z v = false)
    (hb : moveSelected B F l m g k t z v = false) :
    moveSelected U F l m g k t z v = false := by
  rw [←moveSelected_union u, ha, hb]; rfl

lemma mvSelectedJoin {U A B F : Nat → Nat → Nat → List W → Bool}
    (u : ∀ k t z v, U k t z v = (A k t z v || B k t z v))
    {l m g k t z y : Nat} {v : List W}
    (ha : mvSelected A F l m g k t z v y = false)
    (hb : mvSelected B F l m g k t z v y = false) :
    mvSelected U F l m g k t z v y = false := by
  rw [←mvSelected_union u, ha, hb]; rfl

lemma sliceSelectedJoin {U A B F : Nat → Nat → Nat → List W → Bool}
    (u : ∀ k t z v, U k t z v = (A k t z v || B k t z v))
    {N : W → Bool} {l m g k t z y : Nat} {v : List W}
    (ha : sliceSelected N A F l m g k t z v y = false)
    (hb : sliceSelected N B F l m g k t z v y = false) :
    sliceSelected N U F l m g k t z v y = false := by
  rw [←sliceSelected_union u, ha, hb]; rfl

end callbackPartitions
end CallbackMove

namespace SecondStep
noncomputable section callback
open RetentionSplit
lemma boolEta (b : Bool) : Bool.rec false true b = b := by cases b <;> rfl
def topF (F : Nat → List W → Bool) (R : Fin 4 → Bool) (P : Bool → Bool)
    (l m g K H ph k t z : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
        (nodeWith R P F (pos t) l m g
          (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs)))))
    true (Nat.ble v.length 1)


def startF (F : Nat → List W → Bool) (R : Fin 4 → Bool) (P : Bool → Bool)
    (l m g B K t p H ph : Nat) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (child (fun z r => topF F R P l m g K H ph K t z r) g
        (fun h => h v) (Nat.sub B (sumc v)))
      (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)


def checkF (F : Nat → List W → Bool) (R : Fin 4 → Bool) (P : Bool → Bool)
    (E Q : List (Nat × Nat)) (Z K t H ph : Nat) : Bool :=
  (fun l => (fun m => (fun cuts => (fun g => (fun B => (fun p =>
    frc (avl cuts m (rawL E)) (fun v =>
      st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
        anySub (pos t) l v 0 (fun r => startF F R P l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2))))
    (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)


lemma callback_eq (R : Fin 4 → Bool) (P : Bool → Bool)
    (E Q : List (Nat × Nat)) (Z K t H ph : Nat) :
    checkF (look1 (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K K (K-1) t)
      R P E Q Z K t H ph = RetentionSplit.check R P E Q Z K t H ph := by
  simp only [checkF, RetentionSplit.check, frc_eq, st_eq, startF, RetentionSplit.startWith, child, topF, RetentionSplit.topWith]
  rfl
end callback
end SecondStep

namespace SecondStep
noncomputable section concreteStates
def baseW (i : Nat) : W := mkW (PZ rt) (Nat.land (rawP.getD i 0) (mz 0))
def mergedW (i j : Nat) (b : Bool) : W :=
  let a := baseW i
  let c := baseW j
  let x := op (!b) a.a c.a
  let y := op b a.b c.b
  ⟨op b a.s c.s, x, y, Nat.lor x y, 0⟩
def stateG : Nat := pL (rt.map fun _ => 16)
def stateZ : Nat → Nat
  | 0 => 0x15b52b4a5ad5ad2b6b56d4b56d6a56d4b4ed6bd6d4ad6b5ad6b59dad4a5ad4a4e939ce73b5254
  | 1 => 0x14b5694adad4a5696b52d5b52b5a52d5b52d6bdad5ad295a5295a5ad5adad5a4a9394e74b5274
  | 2 => 0x14ad6b5a52d6a5a95ad6b5ad6b6ad694b56d6ad6d6ada95b5ad39dad6a52969ce93a4e33b5294
  | 3 => 0x14a5294a56d6ada94a5294a52b5a52b5b56d6b5ad6adab6b5ad4a5ad6a56b694a93a4e54b5294
  | 4 => 0x15ad294a52d5a52b5ad2b4adab7a5a96b4ed6aded4ad696ad6b3adad4a52949d2939ce35b5254
  | 5 => 0x14a5295ad6d4a5694a5294a5ad7adab6b52d6b5ed5ad295a5294adad5ad6b59529394e55b5274
  | 6 => 0x16ad695ad294b52d5ada96b56f5b5ab5a52b5b5a95a5ad7a52d5ad296b52d4a5272a4e75a4a94
  | 7 => 0x16a52b4a5295b56d4a5ab6b52f6b5a94a4e94ad6949dad7ad6d5ad6b6b56d5a5251a4e75ace94
  | 8 => 0x14a5ad6ad694a56d5b5ad6a5af7b52b5ad295bde969d6d7a5a94a52b5b5a96a5273a4a75a5292
  | 9 => 0x15a5ad6a5294ad2d4b5ad6adaf7b5694a4e94bdeb6a52d7adab39d294b5ab6a5253a4675ad293
  | 10 => 0x15b5694a52b6b52b6ada96b52d5ad6d4a56d5b56b5a5ad5b52d59da96a52d4a4e92a4e73b4a94
  | 11 => 0x14b52b4ad696b5696a5ab6b52b5a52d5ad6d4ad6949dad6b56d5a5ab6ad6d5a4a91a4e74b4e94
  | 12 => 0x16b5294b52b5ad2d6ad694b56f5a5ad6a4ed5b5ab4a56b6ad2b5ada94b52d4a52929ce75b4a54
  | 13 => 0x16b5294b5694a52d6a52b5b52f6adad6ad2d4ad6949d295a5295adab5b56d4a529194e75b4e74
  | 14 => 0x15ad295a52b6a52b5a5695ad6b5b5a96a56d5adab5a5a97b52d3ada96a52949d292a4e35b4a94
  | 15 => 0x14a5294ad296ad694a5294a52d6b5ab6ad6d4ad6949dab7b56d4adab6ad2b595291a4e55b4e94
  | 16 => 0x14a5ad5a5ab5a56b6b5ad6a56d6ad2d4b5695bd6d69d6d5b5a949d6b5a5a96a4e93a4a73b5292
  | 17 => 0x14adad4ada94ad296b5ad6ad2b5a52d5b56b4bdad6a52d6b5ab39d294adab6a4a93a4674b5293
  | 18 => 0x14a52b4b5ab4a52d6b56d4a5af7a52d6b4e95bded49d2b6ad694a56b4b5a94a52939ca75b5252
  | 19 => 0x15ad695b5a94a52d6b52d5adaf7ad6d6b52b4bded5a5295a52939d294b5ab5a529394675b5273
  | 20 => 0x14a56b6a52b5a56b5ad6b5a5ab7b5296b5695aded69d697b5a93a56b5a52969d293a4a35b5292
  | 21 => 0x14a5296ad694a5294a5294a5ad7b56b6b56b4b5ed6a52b7b5ab39d294ad69695293a4655b5293
  | 22 => 0x15adad5a5694b5ab5b5ad6b56d6ad6b4ad2b6bd696adad5a5ad59d2d6a5ad6a4e73a4e73a5294
  | 23 => 0x14a5ad4a52b5b5a94b5ad6b52b5a5294a4e96bdab6adad6adad5a56d6adad6a4a53a4e74ad294
  | 24 => 0x16ad2b4ad694ad2d5b56d4b5af7a5ab5aceb6bde94ad6b6a56b5ad2d4b5ad4a52739ce75a5254
  | 25 => 0x16a5695a52b4a56d4b52d5b5af7ada94a4e96bdeb5ad295a5295ad6d5b5ad5a525394e75ad274
  | 26 => 0x15a56b6a5294a5ab4ad6b5adab7b5a95ad2b6ade96ada97a5ad3ad2d6a52969d273a4e35a5294
  | 27 => 0x14a5296a52b5ada94a5294a5ad7b5a94a4e96b5eb6adab7adad4ad6d6ad6b695253a4e55ad294
  | 28 => 0x14a5695b5295a52d6ada96a56f5b52d6a5694b5ab59d6d7b5294a5695b5294a5292a4a75b4a92
  | 29 => 0x15ad2b4b5694ad2d6a5ab6ad2f6b56d6ad6b4ad6949d2d7b56b39d294b56b5a5291a4675b4e93
  | _ => 0
def stateV : Nat → List W
  | 0 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, mergedW 1 4 false, baseW 0]
  | 1 => [baseW 5, mergedW 1 4 true, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 2 => [baseW 5, baseW 4, mergedW 4 5 false, baseW 3, baseW 2, baseW 1, baseW 0]
  | 3 => [mergedW 4 5 true, baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 4 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, mergedW 1 5 false, baseW 0]
  | 5 => [mergedW 1 5 true, baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 6 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, mergedW 2 3 false, baseW 0]
  | 7 => [baseW 5, baseW 4, mergedW 2 3 true, baseW 3, baseW 2, baseW 1, baseW 0]
  | 8 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0, mergedW 0 3 false]
  | 9 => [baseW 5, baseW 4, mergedW 0 3 true, baseW 3, baseW 2, baseW 1, baseW 0]
  | 10 => [baseW 5, baseW 4, baseW 3, baseW 2, mergedW 2 4 false, baseW 1, baseW 0]
  | 11 => [baseW 5, mergedW 2 4 true, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 12 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0, mergedW 1 2 false]
  | 13 => [baseW 5, baseW 4, baseW 3, mergedW 1 2 true, baseW 2, baseW 1, baseW 0]
  | 14 => [baseW 5, baseW 4, baseW 3, baseW 2, mergedW 2 5 false, baseW 1, baseW 0]
  | 15 => [mergedW 2 5 true, baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 16 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0, mergedW 0 4 false]
  | 17 => [baseW 5, mergedW 0 4 true, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 18 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0, mergedW 0 1 false]
  | 19 => [baseW 5, baseW 4, baseW 3, baseW 2, mergedW 0 1 true, baseW 1, baseW 0]
  | 20 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0, mergedW 0 5 false]
  | 21 => [mergedW 0 5 true, baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 22 => [baseW 5, baseW 4, baseW 3, mergedW 3 4 false, baseW 2, baseW 1, baseW 0]
  | 23 => [baseW 5, mergedW 3 4 true, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 24 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, mergedW 1 3 false, baseW 0]
  | 25 => [baseW 5, baseW 4, mergedW 1 3 true, baseW 3, baseW 2, baseW 1, baseW 0]
  | 26 => [baseW 5, baseW 4, baseW 3, mergedW 3 5 false, baseW 2, baseW 1, baseW 0]
  | 27 => [mergedW 3 5 true, baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0]
  | 28 => [baseW 5, baseW 4, baseW 3, baseW 2, baseW 1, baseW 0, mergedW 0 2 false]
  | 29 => [baseW 5, baseW 4, baseW 3, mergedW 0 2 true, baseW 2, baseW 1, baseW 0]
  | _ => []
def continuation (t i : Nat) : Bool := look1 (lz 0) (mz 0) stateG 13 13 12 t (stateZ i) (stateV i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_0 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x1 0 = F (stateZ 0) (stateV 0) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_1 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x1 0 = F (stateZ 1) (stateV 1) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_2 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x2 0 = F (stateZ 2) (stateV 2) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_3 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x2 0 = F (stateZ 3) (stateV 3) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_4 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x4 0 = F (stateZ 4) (stateV 4) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_5 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x4 0 = F (stateZ 5) (stateV 5) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_6 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x8 0 = F (stateZ 6) (stateV 6) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_7 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x8 0 = F (stateZ 7) (stateV 7) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_8 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x200 0 = F (stateZ 8) (stateV 8) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_9 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x200 0 = F (stateZ 9) (stateV 9) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_10 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x800 0 = F (stateZ 10) (stateV 10) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_11 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x800 0 = F (stateZ 11) (stateV 11) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_12 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x1000 0 = F (stateZ 12) (stateV 12) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_13 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x1000 0 = F (stateZ 13) (stateV 13) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_14 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x2000 0 = F (stateZ 14) (stateV 14) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_15 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x2000 0 = F (stateZ 15) (stateV 15) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_16 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x20000 0 = F (stateZ 16) (stateV 16) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_17 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x20000 0 = F (stateZ 17) (stateV 17) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_18 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x40000 0 = F (stateZ 18) (stateV 18) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_19 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x40000 0 = F (stateZ 19) (stateV 19) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_20 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x80000 0 = F (stateZ 20) (stateV 20) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_21 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x80000 0 = F (stateZ 21) (stateV 21) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_22 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x1000000 0 = F (stateZ 22) (stateV 22) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_23 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x1000000 0 = F (stateZ 23) (stateV 23) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_24 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x2000000 0 = F (stateZ 24) (stateV 24) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_25 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x2000000 0 = F (stateZ 25) (stateV 25) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_26 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x4000000 0 = F (stateZ 26) (stateV 26) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_27 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x4000000 0 = F (stateZ 27) (stateV 27) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_28 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 1 0x20000000 0 = F (stateZ 28) (stateV 28) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_1_29 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 1 0x20000000 0 = F (stateZ 29) (stateV 29) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_0 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x1 0 = F (stateZ 0) (stateV 0) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_1 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x1 0 = F (stateZ 1) (stateV 1) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_2 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x2 0 = F (stateZ 2) (stateV 2) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_3 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x2 0 = F (stateZ 3) (stateV 3) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_4 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x4 0 = F (stateZ 4) (stateV 4) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_5 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x4 0 = F (stateZ 5) (stateV 5) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_6 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x8 0 = F (stateZ 6) (stateV 6) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_7 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x8 0 = F (stateZ 7) (stateV 7) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_8 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x200 0 = F (stateZ 8) (stateV 8) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_9 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x200 0 = F (stateZ 9) (stateV 9) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_10 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x800 0 = F (stateZ 10) (stateV 10) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_11 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x800 0 = F (stateZ 11) (stateV 11) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_12 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x1000 0 = F (stateZ 12) (stateV 12) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_13 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x1000 0 = F (stateZ 13) (stateV 13) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_14 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x2000 0 = F (stateZ 14) (stateV 14) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_15 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x2000 0 = F (stateZ 15) (stateV 15) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_16 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x20000 0 = F (stateZ 16) (stateV 16) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_17 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x20000 0 = F (stateZ 17) (stateV 17) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_18 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x40000 0 = F (stateZ 18) (stateV 18) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_19 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x40000 0 = F (stateZ 19) (stateV 19) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_20 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x80000 0 = F (stateZ 20) (stateV 20) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_21 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x80000 0 = F (stateZ 21) (stateV 21) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_22 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x1000000 0 = F (stateZ 22) (stateV 22) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_23 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x1000000 0 = F (stateZ 23) (stateV 23) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_24 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x2000000 0 = F (stateZ 24) (stateV 24) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_25 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x2000000 0 = F (stateZ 25) (stateV 25) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_26 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x4000000 0 = F (stateZ 26) (stateV 26) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_27 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x4000000 0 = F (stateZ 27) (stateV 27) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_28 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) (!·) [] rt 0 13 2 0x20000000 0 = F (stateZ 28) (stateV 28) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cb_2_29 (F : Nat → List W → Bool) : checkF F (RetentionSplit.bucket 3) id [] rt 0 13 2 0x20000000 0 = F (stateZ 29) (stateV 29) := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
end concreteStates
end SecondStep

namespace SecondStep
noncomputable section unaryCallback
open ExactUnarySplit
def uTopF (F : Nat → Nat → List W → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (F y z v) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)

def uStartF (F : Nat → Nat → List W → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => uTopF F l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)

def uCheckF (F : Nat → Nat → List W → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => uStartF F l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)

lemma uCallback_eq (U : W → Bool) (E Q : List (Nat × Nat)) (Z K t H ph : Nat) :
  uCheckF (fun y z v => sliceMove U (look (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K)
    (lz Z) (mz Z) (pL (Q.map fun _ => 16)) K t z v y) E Q Z K t H ph =
  sliceCheck U E Q Z K t H ph := by
  simp only [uCheckF, sliceCheck, frc_eq, st_eq, uStartF, sliceStart, child, uTopF, sliceTop]
def rootV : List W := [baseW 5,baseW 4,baseW 3,baseW 2,baseW 1,baseW 0]
def rootZ : Nat := Nat.sub (pL (rt.map fun e => 16 + (13-e.2))) (sumc rootV)
def unaryContinuation (U : W → Bool) (t : Nat) (F : Nat → Nat → Nat → List W → Bool) : Bool :=
  sliceMove U F (lz 0) (mz 0) stateG 13 t rootZ rootV 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uCb1 (F : Nat → Nat → List W → Bool) : uCheckF F [] rt 0 13 1 0 1 = F 0 rootZ rootV := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
lemma uRoot1 (U : W → Bool) : sliceCheck U [] rt 0 13 1 0 1 = unaryContinuation U 1 (look (lz 0) (mz 0) stateG 13) := by
  rw [←uCallback_eq, uCb1]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uCb2 (F : Nat → Nat → List W → Bool) : uCheckF F [] rt 0 13 2 0 1 = F 0 rootZ rootV := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
lemma uRoot2 (U : W → Bool) : sliceCheck U [] rt 0 13 2 0 1 = unaryContinuation U 2 (look (lz 0) (mz 0) stateG 13) := by
  rw [←uCallback_eq, uCb2]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uCb3 (F : Nat → Nat → List W → Bool) : uCheckF F [] rt 0 13 3 0 1 = F 0 rootZ rootV := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
lemma uRoot3 (U : W → Bool) : sliceCheck U [] rt 0 13 3 0 1 = unaryContinuation U 3 (look (lz 0) (mz 0) stateG 13) := by
  rw [←uCallback_eq, uCb3]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uCb4 (F : Nat → Nat → List W → Bool) : uCheckF F [] rt 0 13 4 0 1 = F 0 rootZ rootV := by
  conv_lhs => reduce
  simp only [boolEta]
  rfl
lemma uRoot4 (U : W → Bool) : sliceCheck U [] rt 0 13 4 0 1 = unaryContinuation U 4 (look (lz 0) (mz 0) stateG 13) := by
  rw [←uCallback_eq, uCb4]
  rfl
end unaryCallback
end SecondStep

namespace SecondStep
noncomputable section hashCertificates
open CallbackMove
def code (n z : Nat) (v : List W) : Nat := (v.foldl (fun a w => a+w.s) z % 257) % n
def route (n b : Nat) : Nat → Nat → Nat → List W → Bool := fun _ _ z v => code n z v == b
def B (t i H : Nat) : Bool := binaryHead (fun _ => true) (fun _ => true) (lz 0) (mz 0) stateG 13 12 H 12 t (stateZ i) (stateV i)
def M (t i b : Nat) : Bool := moveSelected (route 16 b) (look (lz 0) (mz 0) stateG 13) (lz 0) (mz 0) stateG 12 t (stateZ i) (stateV i)
def U (t b : Nat) : Bool := mvSelected (route 32 b) (look (lz 0) (mz 0) stateG 13) (lz 0) (mz 0) stateG 13 t rootZ rootV 0
def B12 (i H : Nat) : Bool := B 1 i H || B 2 i H
def M12 (i b : Nat) : Bool := M 1 i b || M 2 i b
abbrev Cert (b : Bool) := {_u : Unit // b = false}
lemma lf {a b : Bool} (h : (a || b) = false) : a = false := by cases a <;> cases b <;> simp_all
lemma rf {a b : Bool} (h : (a || b) = false) : b = false := by cases a <;> cases b <;> simp_all
lemma cover16 (k t z : Nat) (v : List W) : true = ((((route 16 0 k t z v || route 16 1 k t z v) || (route 16 2 k t z v || route 16 3 k t z v)) || ((route 16 4 k t z v || route 16 5 k t z v) || (route 16 6 k t z v || route 16 7 k t z v))) || (((route 16 8 k t z v || route 16 9 k t z v) || (route 16 10 k t z v || route 16 11 k t z v)) || ((route 16 12 k t z v || route 16 13 k t z v) || (route 16 14 k t z v || route 16 15 k t z v)))) := by
  have h : code 16 z v < 16 := Nat.mod_lt _ (by decide)
  unfold route
  generalize code 16 z v = r at h ⊢
  interval_cases r <;> decide
lemma cover32 (k t z : Nat) (v : List W) : true = (((((route 32 0 k t z v || route 32 1 k t z v) || (route 32 2 k t z v || route 32 3 k t z v)) || ((route 32 4 k t z v || route 32 5 k t z v) || (route 32 6 k t z v || route 32 7 k t z v))) || (((route 32 8 k t z v || route 32 9 k t z v) || (route 32 10 k t z v || route 32 11 k t z v)) || ((route 32 12 k t z v || route 32 13 k t z v) || (route 32 14 k t z v || route 32 15 k t z v)))) || ((((route 32 16 k t z v || route 32 17 k t z v) || (route 32 18 k t z v || route 32 19 k t z v)) || ((route 32 20 k t z v || route 32 21 k t z v) || (route 32 22 k t z v || route 32 23 k t z v))) || (((route 32 24 k t z v || route 32 25 k t z v) || (route 32 26 k t z v || route 32 27 k t z v)) || ((route 32 28 k t z v || route 32 29 k t z v) || (route 32 30 k t z v || route 32 31 k t z v))))) := by
  have h : code 32 z v < 32 := Nat.mod_lt _ (by decide)
  unfold route
  generalize code 32 z v = r at h ⊢
  interval_cases r <;> decide
lemma joinM (t i : Nat)
    (h0 : M t i 0 = false)
    (h1 : M t i 1 = false)
    (h2 : M t i 2 = false)
    (h3 : M t i 3 = false)
    (h4 : M t i 4 = false)
    (h5 : M t i 5 = false)
    (h6 : M t i 6 = false)
    (h7 : M t i 7 = false)
    (h8 : M t i 8 = false)
    (h9 : M t i 9 = false)
    (h10 : M t i 10 = false)
    (h11 : M t i 11 = false)
    (h12 : M t i 12 = false)
    (h13 : M t i 13 = false)
    (h14 : M t i 14 = false)
    (h15 : M t i 15 = false)
    : moveHead (lz 0) (mz 0) stateG 13 12 t (stateZ i) (stateV i) = false := by
  change moveF (look (lz 0) (mz 0) stateG 13) (lz 0) (mz 0) stateG 12 t (stateZ i) (stateV i) = false
  rw [←moveSelected_all]
  exact moveSelectedJoin cover16 (moveSelectedJoin (fun _ _ _ _ => rfl) (moveSelectedJoin (fun _ _ _ _ => rfl) (moveSelectedJoin (fun _ _ _ _ => rfl) h0 h1) (moveSelectedJoin (fun _ _ _ _ => rfl) h2 h3)) (moveSelectedJoin (fun _ _ _ _ => rfl) (moveSelectedJoin (fun _ _ _ _ => rfl) h4 h5) (moveSelectedJoin (fun _ _ _ _ => rfl) h6 h7))) (moveSelectedJoin (fun _ _ _ _ => rfl) (moveSelectedJoin (fun _ _ _ _ => rfl) (moveSelectedJoin (fun _ _ _ _ => rfl) h8 h9) (moveSelectedJoin (fun _ _ _ _ => rfl) h10 h11)) (moveSelectedJoin (fun _ _ _ _ => rfl) (moveSelectedJoin (fun _ _ _ _ => rfl) h12 h13) (moveSelectedJoin (fun _ _ _ _ => rfl) h14 h15)))
lemma joinU (t : Nat)
    (h0 : U t 0 = false)
    (h1 : U t 1 = false)
    (h2 : U t 2 = false)
    (h3 : U t 3 = false)
    (h4 : U t 4 = false)
    (h5 : U t 5 = false)
    (h6 : U t 6 = false)
    (h7 : U t 7 = false)
    (h8 : U t 8 = false)
    (h9 : U t 9 = false)
    (h10 : U t 10 = false)
    (h11 : U t 11 = false)
    (h12 : U t 12 = false)
    (h13 : U t 13 = false)
    (h14 : U t 14 = false)
    (h15 : U t 15 = false)
    (h16 : U t 16 = false)
    (h17 : U t 17 = false)
    (h18 : U t 18 = false)
    (h19 : U t 19 = false)
    (h20 : U t 20 = false)
    (h21 : U t 21 = false)
    (h22 : U t 22 = false)
    (h23 : U t 23 = false)
    (h24 : U t 24 = false)
    (h25 : U t 25 = false)
    (h26 : U t 26 = false)
    (h27 : U t 27 = false)
    (h28 : U t 28 = false)
    (h29 : U t 29 = false)
    (h30 : U t 30 = false)
    (h31 : U t 31 = false)
    : mv (look (lz 0) (mz 0) stateG 13) (lz 0) (mz 0) stateG 13 t rootZ rootV 0 = false := by
  rw [←mvSelected_all]
  exact mvSelectedJoin cover32 (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) h0 h1) (mvSelectedJoin (fun _ _ _ _ => rfl) h2 h3)) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) h4 h5) (mvSelectedJoin (fun _ _ _ _ => rfl) h6 h7))) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) h8 h9) (mvSelectedJoin (fun _ _ _ _ => rfl) h10 h11)) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) h12 h13) (mvSelectedJoin (fun _ _ _ _ => rfl) h14 h15)))) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) h16 h17) (mvSelectedJoin (fun _ _ _ _ => rfl) h18 h19)) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) h20 h21) (mvSelectedJoin (fun _ _ _ _ => rfl) h22 h23))) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) h24 h25) (mvSelectedJoin (fun _ _ _ _ => rfl) h26 h27)) (mvSelectedJoin (fun _ _ _ _ => rfl) (mvSelectedJoin (fun _ _ _ _ => rfl) h28 h29) (mvSelectedJoin (fun _ _ _ _ => rfl) h30 h31))))
lemma joinBMask {t i u a b : Nat}
    (h : ∀ r : Fin 33, hb u r.val = (hb a r.val || hb b r.val))
    (ha : B t i a = false) (hb' : B t i b = false) : B t i u = false :=
  hashJoin (hash_union_mod (fun r hr => h ⟨r,hr⟩)) ha hb'
lemma joinB (t i : Nat)
    (h0 : B t i 0x1 = false)
    (h1 : B t i 0x2 = false)
    (h2 : B t i 0x4 = false)
    (h3 : B t i 0x8 = false)
    (h4 : B t i 0x200 = false)
    (h5 : B t i 0x800 = false)
    (h6 : B t i 0x1000 = false)
    (h7 : B t i 0x2000 = false)
    (h8 : B t i 0x20000 = false)
    (h9 : B t i 0x40000 = false)
    (h10 : B t i 0x80000 = false)
    (h11 : B t i 0x1000000 = false)
    (h12 : B t i 0x2000000 = false)
    (h13 : B t i 0x4000000 = false)
    (h14 : B t i 0x20000000 = false)
    (h15 : B t i 0x1d8f1c5f0 = false)
    : binaryHead (fun _ => true) (fun _ => true) (lz 0) (mz 0) stateG 13 12 FF 12 t (stateZ i) (stateV i) = false := by
  exact (joinBMask (u := 0x1ffffffff) (by decide) (joinBMask (u := 0x3a0f) (by decide) (joinBMask (u := 0xf) (by decide) (joinBMask (u := 0x3) (by decide) h0 h1) (joinBMask (u := 0xc) (by decide) h2 h3)) (joinBMask (u := 0x3a00) (by decide) (joinBMask (u := 0xa00) (by decide) h4 h5) (joinBMask (u := 0x3000) (by decide) h6 h7))) (joinBMask (u := 0x1ffffc5f0) (by decide) (joinBMask (u := 0x10e0000) (by decide) (joinBMask (u := 0x60000) (by decide) h8 h9) (joinBMask (u := 0x1080000) (by decide) h10 h11)) (joinBMask (u := 0x1fef1c5f0) (by decide) (joinBMask (u := 0x6000000) (by decide) h12 h13) (joinBMask (u := 0x1f8f1c5f0) (by decide) h14 h15))))
end hashCertificates
end SecondStep

open SecondStep
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c0_w : { _u : Unit // chk [] rt 0 12 0 0x1 0 = false } := ⟨(), by decide +kernel⟩
theorem k12t0c0 : chk [] rt 0 12 0 0x1 0 = false := k12t0c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c1_w : { _u : Unit // chk [] rt 0 12 0 0x2 0 = false } := ⟨k12t0c0_w.1, by decide +kernel⟩
theorem k12t0c1 : chk [] rt 0 12 0 0x2 0 = false := k12t0c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c2_w : { _u : Unit // chk [] rt 0 12 0 0x4 0 = false } := ⟨k12t0c1_w.1, by decide +kernel⟩
theorem k12t0c2 : chk [] rt 0 12 0 0x4 0 = false := k12t0c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c3_w : { _u : Unit // chk [] rt 0 12 0 0x8 0 = false } := ⟨k12t0c2_w.1, by decide +kernel⟩
theorem k12t0c3 : chk [] rt 0 12 0 0x8 0 = false := k12t0c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c4_w : { _u : Unit // chk [] rt 0 12 0 0x200 0 = false } := ⟨k12t0c3_w.1, by decide +kernel⟩
theorem k12t0c4 : chk [] rt 0 12 0 0x200 0 = false := k12t0c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c5_w : { _u : Unit // chk [] rt 0 12 0 0x800 0 = false } := ⟨k12t0c4_w.1, by decide +kernel⟩
theorem k12t0c5 : chk [] rt 0 12 0 0x800 0 = false := k12t0c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c6_w : { _u : Unit // chk [] rt 0 12 0 0x1000 0 = false } := ⟨k12t0c5_w.1, by decide +kernel⟩
theorem k12t0c6 : chk [] rt 0 12 0 0x1000 0 = false := k12t0c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c7_w : { _u : Unit // chk [] rt 0 12 0 0x2000 0 = false } := ⟨k12t0c6_w.1, by decide +kernel⟩
theorem k12t0c7 : chk [] rt 0 12 0 0x2000 0 = false := k12t0c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c8_w : { _u : Unit // chk [] rt 0 12 0 0x20000 0 = false } := ⟨k12t0c7_w.1, by decide +kernel⟩
theorem k12t0c8 : chk [] rt 0 12 0 0x20000 0 = false := k12t0c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c9_w : { _u : Unit // chk [] rt 0 12 0 0x40000 0 = false } := ⟨k12t0c8_w.1, by decide +kernel⟩
theorem k12t0c9 : chk [] rt 0 12 0 0x40000 0 = false := k12t0c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c10_w : { _u : Unit // chk [] rt 0 12 0 0x80000 0 = false } := ⟨k12t0c9_w.1, by decide +kernel⟩
theorem k12t0c10 : chk [] rt 0 12 0 0x80000 0 = false := k12t0c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c11_w : { _u : Unit // chk [] rt 0 12 0 0x1000000 0 = false } := ⟨k12t0c10_w.1, by decide +kernel⟩
theorem k12t0c11 : chk [] rt 0 12 0 0x1000000 0 = false := k12t0c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c12_w : { _u : Unit // chk [] rt 0 12 0 0x2000000 0 = false } := ⟨k12t0c11_w.1, by decide +kernel⟩
theorem k12t0c12 : chk [] rt 0 12 0 0x2000000 0 = false := k12t0c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c13_w : { _u : Unit // chk [] rt 0 12 0 0x4000000 0 = false } := ⟨k12t0c12_w.1, by decide +kernel⟩
theorem k12t0c13 : chk [] rt 0 12 0 0x4000000 0 = false := k12t0c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c14_w : { _u : Unit // chk [] rt 0 12 0 0x20000000 0 = false } := ⟨k12t0c13_w.1, by decide +kernel⟩
theorem k12t0c14 : chk [] rt 0 12 0 0x20000000 0 = false := k12t0c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c15_w : { _u : Unit // chk [] rt 0 12 0 0x1d8f1c5f0 0 = false } := ⟨k12t0c14_w.1, by decide +kernel⟩
theorem k12t0c15 : chk [] rt 0 12 0 0x1d8f1c5f0 0 = false := k12t0c15_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t0c16_w : { _u : Unit // chk [] rt 0 12 0 0x0 1 = false } := ⟨k12t0c15_w.1, by decide +kernel⟩
theorem k12t0c16 : chk [] rt 0 12 0 0x0 1 = false := k12t0c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t0full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k12t0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 0 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k12t0full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k12t0c0
  · subst p; exact k12t0c1
  · subst p; exact k12t0c2
  · subst p; exact k12t0c3
  · subst p; exact k12t0c4
  · subst p; exact k12t0c5
  · subst p; exact k12t0c6
  · subst p; exact k12t0c7
  · subst p; exact k12t0c8
  · subst p; exact k12t0c9
  · subst p; exact k12t0c10
  · subst p; exact k12t0c11
  · subst p; exact k12t0c12
  · subst p; exact k12t0c13
  · subst p; exact k12t0c14
  · subst p; exact k12t0c15
  · subst p; exact k12t0c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c0_w : { _u : Unit // chk [] rt 0 12 1 0x1 0 = false } := ⟨k12t0c16_w.1, by decide +kernel⟩
theorem k12t1c0 : chk [] rt 0 12 1 0x1 0 = false := k12t1c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c1_w : { _u : Unit // chk [] rt 0 12 1 0x2 0 = false } := ⟨k12t1c0_w.1, by decide +kernel⟩
theorem k12t1c1 : chk [] rt 0 12 1 0x2 0 = false := k12t1c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c2_w : { _u : Unit // chk [] rt 0 12 1 0x4 0 = false } := ⟨k12t1c1_w.1, by decide +kernel⟩
theorem k12t1c2 : chk [] rt 0 12 1 0x4 0 = false := k12t1c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c3_w : { _u : Unit // chk [] rt 0 12 1 0x8 0 = false } := ⟨k12t1c2_w.1, by decide +kernel⟩
theorem k12t1c3 : chk [] rt 0 12 1 0x8 0 = false := k12t1c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c4_w : { _u : Unit // chk [] rt 0 12 1 0x200 0 = false } := ⟨k12t1c3_w.1, by decide +kernel⟩
theorem k12t1c4 : chk [] rt 0 12 1 0x200 0 = false := k12t1c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c5_w : { _u : Unit // chk [] rt 0 12 1 0x800 0 = false } := ⟨k12t1c4_w.1, by decide +kernel⟩
theorem k12t1c5 : chk [] rt 0 12 1 0x800 0 = false := k12t1c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c6_w : { _u : Unit // chk [] rt 0 12 1 0x1000 0 = false } := ⟨k12t1c5_w.1, by decide +kernel⟩
theorem k12t1c6 : chk [] rt 0 12 1 0x1000 0 = false := k12t1c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c7_w : { _u : Unit // chk [] rt 0 12 1 0x2000 0 = false } := ⟨k12t1c6_w.1, by decide +kernel⟩
theorem k12t1c7 : chk [] rt 0 12 1 0x2000 0 = false := k12t1c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c8_w : { _u : Unit // chk [] rt 0 12 1 0x20000 0 = false } := ⟨k12t1c7_w.1, by decide +kernel⟩
theorem k12t1c8 : chk [] rt 0 12 1 0x20000 0 = false := k12t1c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c9_w : { _u : Unit // chk [] rt 0 12 1 0x40000 0 = false } := ⟨k12t1c8_w.1, by decide +kernel⟩
theorem k12t1c9 : chk [] rt 0 12 1 0x40000 0 = false := k12t1c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c10_w : { _u : Unit // chk [] rt 0 12 1 0x80000 0 = false } := ⟨k12t1c9_w.1, by decide +kernel⟩
theorem k12t1c10 : chk [] rt 0 12 1 0x80000 0 = false := k12t1c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c11_w : { _u : Unit // chk [] rt 0 12 1 0x1000000 0 = false } := ⟨k12t1c10_w.1, by decide +kernel⟩
theorem k12t1c11 : chk [] rt 0 12 1 0x1000000 0 = false := k12t1c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c12_w : { _u : Unit // chk [] rt 0 12 1 0x2000000 0 = false } := ⟨k12t1c11_w.1, by decide +kernel⟩
theorem k12t1c12 : chk [] rt 0 12 1 0x2000000 0 = false := k12t1c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c13_w : { _u : Unit // chk [] rt 0 12 1 0x4000000 0 = false } := ⟨k12t1c12_w.1, by decide +kernel⟩
theorem k12t1c13 : chk [] rt 0 12 1 0x4000000 0 = false := k12t1c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c14_w : { _u : Unit // chk [] rt 0 12 1 0x20000000 0 = false } := ⟨k12t1c13_w.1, by decide +kernel⟩
theorem k12t1c14 : chk [] rt 0 12 1 0x20000000 0 = false := k12t1c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c15_w : { _u : Unit // chk [] rt 0 12 1 0x1d8f1c5f0 0 = false } := ⟨k12t1c14_w.1, by decide +kernel⟩
theorem k12t1c15 : chk [] rt 0 12 1 0x1d8f1c5f0 0 = false := k12t1c15_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t1c16_w : { _u : Unit // chk [] rt 0 12 1 0x0 1 = false } := ⟨k12t1c15_w.1, by decide +kernel⟩
theorem k12t1c16 : chk [] rt 0 12 1 0x0 1 = false := k12t1c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t1full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k12t1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 1 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k12t1full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k12t1c0
  · subst p; exact k12t1c1
  · subst p; exact k12t1c2
  · subst p; exact k12t1c3
  · subst p; exact k12t1c4
  · subst p; exact k12t1c5
  · subst p; exact k12t1c6
  · subst p; exact k12t1c7
  · subst p; exact k12t1c8
  · subst p; exact k12t1c9
  · subst p; exact k12t1c10
  · subst p; exact k12t1c11
  · subst p; exact k12t1c12
  · subst p; exact k12t1c13
  · subst p; exact k12t1c14
  · subst p; exact k12t1c15
  · subst p; exact k12t1c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c0_w : { _u : Unit // chk [] rt 0 12 2 0x1 0 = false } := ⟨k12t1c16_w.1, by decide +kernel⟩
theorem k12t2c0 : chk [] rt 0 12 2 0x1 0 = false := k12t2c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c1_w : { _u : Unit // chk [] rt 0 12 2 0x2 0 = false } := ⟨k12t2c0_w.1, by decide +kernel⟩
theorem k12t2c1 : chk [] rt 0 12 2 0x2 0 = false := k12t2c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c2_w : { _u : Unit // chk [] rt 0 12 2 0x4 0 = false } := ⟨k12t2c1_w.1, by decide +kernel⟩
theorem k12t2c2 : chk [] rt 0 12 2 0x4 0 = false := k12t2c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c3_w : { _u : Unit // chk [] rt 0 12 2 0x8 0 = false } := ⟨k12t2c2_w.1, by decide +kernel⟩
theorem k12t2c3 : chk [] rt 0 12 2 0x8 0 = false := k12t2c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c4_w : { _u : Unit // chk [] rt 0 12 2 0x200 0 = false } := ⟨k12t2c3_w.1, by decide +kernel⟩
theorem k12t2c4 : chk [] rt 0 12 2 0x200 0 = false := k12t2c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c5_w : { _u : Unit // chk [] rt 0 12 2 0x800 0 = false } := ⟨k12t2c4_w.1, by decide +kernel⟩
theorem k12t2c5 : chk [] rt 0 12 2 0x800 0 = false := k12t2c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c6_w : { _u : Unit // chk [] rt 0 12 2 0x1000 0 = false } := ⟨k12t2c5_w.1, by decide +kernel⟩
theorem k12t2c6 : chk [] rt 0 12 2 0x1000 0 = false := k12t2c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c7_w : { _u : Unit // chk [] rt 0 12 2 0x2000 0 = false } := ⟨k12t2c6_w.1, by decide +kernel⟩
theorem k12t2c7 : chk [] rt 0 12 2 0x2000 0 = false := k12t2c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c8_w : { _u : Unit // chk [] rt 0 12 2 0x20000 0 = false } := ⟨k12t2c7_w.1, by decide +kernel⟩
theorem k12t2c8 : chk [] rt 0 12 2 0x20000 0 = false := k12t2c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c9_w : { _u : Unit // chk [] rt 0 12 2 0x40000 0 = false } := ⟨k12t2c8_w.1, by decide +kernel⟩
theorem k12t2c9 : chk [] rt 0 12 2 0x40000 0 = false := k12t2c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c10_w : { _u : Unit // chk [] rt 0 12 2 0x80000 0 = false } := ⟨k12t2c9_w.1, by decide +kernel⟩
theorem k12t2c10 : chk [] rt 0 12 2 0x80000 0 = false := k12t2c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c11_w : { _u : Unit // chk [] rt 0 12 2 0x1000000 0 = false } := ⟨k12t2c10_w.1, by decide +kernel⟩
theorem k12t2c11 : chk [] rt 0 12 2 0x1000000 0 = false := k12t2c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c12_w : { _u : Unit // chk [] rt 0 12 2 0x2000000 0 = false } := ⟨k12t2c11_w.1, by decide +kernel⟩
theorem k12t2c12 : chk [] rt 0 12 2 0x2000000 0 = false := k12t2c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c13_w : { _u : Unit // chk [] rt 0 12 2 0x4000000 0 = false } := ⟨k12t2c12_w.1, by decide +kernel⟩
theorem k12t2c13 : chk [] rt 0 12 2 0x4000000 0 = false := k12t2c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c14_w : { _u : Unit // chk [] rt 0 12 2 0x20000000 0 = false } := ⟨k12t2c13_w.1, by decide +kernel⟩
theorem k12t2c14 : chk [] rt 0 12 2 0x20000000 0 = false := k12t2c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c15_w : { _u : Unit // chk [] rt 0 12 2 0x1d8f1c5f0 0 = false } := ⟨k12t2c14_w.1, by decide +kernel⟩
theorem k12t2c15 : chk [] rt 0 12 2 0x1d8f1c5f0 0 = false := k12t2c15_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t2c16_w : { _u : Unit // chk [] rt 0 12 2 0x0 1 = false } := ⟨k12t2c15_w.1, by decide +kernel⟩
theorem k12t2c16 : chk [] rt 0 12 2 0x0 1 = false := k12t2c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t2full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k12t2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 2 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k12t2full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k12t2c0
  · subst p; exact k12t2c1
  · subst p; exact k12t2c2
  · subst p; exact k12t2c3
  · subst p; exact k12t2c4
  · subst p; exact k12t2c5
  · subst p; exact k12t2c6
  · subst p; exact k12t2c7
  · subst p; exact k12t2c8
  · subst p; exact k12t2c9
  · subst p; exact k12t2c10
  · subst p; exact k12t2c11
  · subst p; exact k12t2c12
  · subst p; exact k12t2c13
  · subst p; exact k12t2c14
  · subst p; exact k12t2c15
  · subst p; exact k12t2c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t3c0_w : { _u : Unit // chk [] rt 0 12 3 0x1ffffffff 0 = false } := ⟨k12t2c16_w.1, by decide +kernel⟩
theorem k12t3c0 : chk [] rt 0 12 3 0x1ffffffff 0 = false := k12t3c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t3c1_w : { _u : Unit // chk [] rt 0 12 3 0x0 1 = false } := ⟨k12t3c0_w.1, by decide +kernel⟩
theorem k12t3c1 : chk [] rt 0 12 3 0x0 1 = false := k12t3c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12t3full : mFull [(0x1ffffffff, 0), (0x0, 1)] = true := by decide +kernel
lemma k12t3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 3 p.1 p.2 = false := by
  refine ⟨[(0x1ffffffff, 0), (0x0, 1)], k12t3full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · subst p; exact k12t3c0
  · subst p; exact k12t3c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t4ok_w : { _u : Unit // chk [] rt 0 12 4 FF 1 = false } := ⟨k12t3c1_w.1, by decide +kernel⟩
theorem k12t4ok : chk [] rt 0 12 4 FF 1 = false := k12t4ok_w.2
lemma k12t4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 4 p.1 p.2 = false := one k12t4ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t5ok_w : { _u : Unit // chk [] rt 0 12 5 FF 1 = false } := ⟨k12t4ok_w.1, by decide +kernel⟩
theorem k12t5ok : chk [] rt 0 12 5 FF 1 = false := k12t5ok_w.2
lemma k12t5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 5 p.1 p.2 = false := one k12t5ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t6ok_w : { _u : Unit // chk [] rt 0 12 6 FF 1 = false } := ⟨k12t5ok_w.1, by decide +kernel⟩
theorem k12t6ok : chk [] rt 0 12 6 FF 1 = false := k12t6ok_w.2
lemma k12t6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 6 p.1 p.2 = false := one k12t6ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t7ok_w : { _u : Unit // chk [] rt 0 12 7 FF 1 = false } := ⟨k12t6ok_w.1, by decide +kernel⟩
theorem k12t7ok : chk [] rt 0 12 7 FF 1 = false := k12t7ok_w.2
lemma k12t7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 7 p.1 p.2 = false := one k12t7ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t8ok_w : { _u : Unit // chk [] rt 0 12 8 FF 1 = false } := ⟨k12t7ok_w.1, by decide +kernel⟩
theorem k12t8ok : chk [] rt 0 12 8 FF 1 = false := k12t8ok_w.2
lemma k12t8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 8 p.1 p.2 = false := one k12t8ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t9ok_w : { _u : Unit // chk [] rt 0 12 9 FF 1 = false } := ⟨k12t8ok_w.1, by decide +kernel⟩
theorem k12t9ok : chk [] rt 0 12 9 FF 1 = false := k12t9ok_w.2
lemma k12t9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 9 p.1 p.2 = false := one k12t9ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t10ok_w : { _u : Unit // chk [] rt 0 12 10 FF 1 = false } := ⟨k12t9ok_w.1, by decide +kernel⟩
theorem k12t10ok : chk [] rt 0 12 10 FF 1 = false := k12t10ok_w.2
lemma k12t10 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 10 p.1 p.2 = false := one k12t10ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t11ok_w : { _u : Unit // chk [] rt 0 12 11 FF 1 = false } := ⟨k12t10ok_w.1, by decide +kernel⟩
theorem k12t11ok : chk [] rt 0 12 11 FF 1 = false := k12t11ok_w.2
lemma k12t11 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 11 p.1 p.2 = false := one k12t11ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k12t12ok_w : { _u : Unit // chk [] rt 0 12 12 FF 1 = false } := ⟨k12t11ok_w.1, by decide +kernel⟩
theorem k12t12ok : chk [] rt 0 12 12 FF 1 = false := k12t12ok_w.2
lemma k12t12 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 12 12 p.1 p.2 = false := one k12t12ok
noncomputable section deepCertificates
def j0 : Cert (B12 0 0x1) := ⟨k12t12ok_w.1, by decide +kernel⟩
def j1 : Cert (B12 0 0x2) := ⟨j0.1, by decide +kernel⟩
def j2 : Cert (B12 0 0x4) := ⟨j1.1, by decide +kernel⟩
def j3 : Cert (B12 0 0x8) := ⟨j2.1, by decide +kernel⟩
def j4 : Cert (B12 0 0x200) := ⟨j3.1, by decide +kernel⟩
def j5 : Cert (B12 0 0x800) := ⟨j4.1, by decide +kernel⟩
def j6 : Cert (B12 0 0x1000) := ⟨j5.1, by decide +kernel⟩
def j7 : Cert (B12 0 0x2000) := ⟨j6.1, by decide +kernel⟩
def j8 : Cert (B12 0 0x20000) := ⟨j7.1, by decide +kernel⟩
def j9 : Cert (B12 0 0x40000) := ⟨j8.1, by decide +kernel⟩
def j10 : Cert (B12 0 0x80000) := ⟨j9.1, by decide +kernel⟩
def j11 : Cert (B12 0 0x1000000) := ⟨j10.1, by decide +kernel⟩
def j12 : Cert (B12 0 0x2000000) := ⟨j11.1, by decide +kernel⟩
def j13 : Cert (B12 0 0x4000000) := ⟨j12.1, by decide +kernel⟩
def j14 : Cert (B12 0 0x20000000) := ⟨j13.1, by decide +kernel⟩
def j15 : Cert (B12 0 0x1d8f1c5f0) := ⟨j14.1, by decide +kernel⟩
def j16 : Cert (M12 0 0) := ⟨j15.1, by decide +kernel⟩
def j17 : Cert (M12 0 1) := ⟨j16.1, by decide +kernel⟩
def j18 : Cert (M12 0 2) := ⟨j17.1, by decide +kernel⟩
def j19 : Cert (M12 0 3) := ⟨j18.1, by decide +kernel⟩
def j20 : Cert (M12 0 4) := ⟨j19.1, by decide +kernel⟩
def j21 : Cert (M12 0 5) := ⟨j20.1, by decide +kernel⟩
def j22 : Cert (M12 0 6) := ⟨j21.1, by decide +kernel⟩
def j23 : Cert (M12 0 7) := ⟨j22.1, by decide +kernel⟩
def j24 : Cert (M12 0 8) := ⟨j23.1, by decide +kernel⟩
def j25 : Cert (M12 0 9) := ⟨j24.1, by decide +kernel⟩
def j26 : Cert (M12 0 10) := ⟨j25.1, by decide +kernel⟩
def j27 : Cert (M12 0 11) := ⟨j26.1, by decide +kernel⟩
def j28 : Cert (M12 0 12) := ⟨j27.1, by decide +kernel⟩
def j29 : Cert (M12 0 13) := ⟨j28.1, by decide +kernel⟩
def j30 : Cert (M12 0 14) := ⟨j29.1, by decide +kernel⟩
def j31 : Cert (M12 0 15) := ⟨j30.1, by decide +kernel⟩
def v1_0 : Cert (continuation 1 0) := ⟨j31.1, look1FullJoin (joinB 1 0 (lf j0.2) (lf j1.2) (lf j2.2) (lf j3.2) (lf j4.2) (lf j5.2) (lf j6.2) (lf j7.2) (lf j8.2) (lf j9.2) (lf j10.2) (lf j11.2) (lf j12.2) (lf j13.2) (lf j14.2) (lf j15.2)) (joinM 1 0 (lf j16.2) (lf j17.2) (lf j18.2) (lf j19.2) (lf j20.2) (lf j21.2) (lf j22.2) (lf j23.2) (lf j24.2) (lf j25.2) (lf j26.2) (lf j27.2) (lf j28.2) (lf j29.2) (lf j30.2) (lf j31.2))⟩
def v2_0 : Cert (continuation 2 0) := ⟨v1_0.1, look1FullJoin (joinB 2 0 (rf j0.2) (rf j1.2) (rf j2.2) (rf j3.2) (rf j4.2) (rf j5.2) (rf j6.2) (rf j7.2) (rf j8.2) (rf j9.2) (rf j10.2) (rf j11.2) (rf j12.2) (rf j13.2) (rf j14.2) (rf j15.2)) (joinM 2 0 (rf j16.2) (rf j17.2) (rf j18.2) (rf j19.2) (rf j20.2) (rf j21.2) (rf j22.2) (rf j23.2) (rf j24.2) (rf j25.2) (rf j26.2) (rf j27.2) (rf j28.2) (rf j29.2) (rf j30.2) (rf j31.2))⟩
def j32 : Cert (B12 1 0x1) := ⟨v2_0.1, by decide +kernel⟩
def j33 : Cert (B12 1 0x2) := ⟨j32.1, by decide +kernel⟩
def j34 : Cert (B12 1 0x4) := ⟨j33.1, by decide +kernel⟩
def j35 : Cert (B12 1 0x8) := ⟨j34.1, by decide +kernel⟩
def j36 : Cert (B 1 1 0x200) := ⟨j35.1, by decide +kernel⟩
def j37 : Cert (B 2 1 0x200) := ⟨j36.1, by decide +kernel⟩
def j38 : Cert (B12 1 0x800) := ⟨j37.1, by decide +kernel⟩
def j39 : Cert (B12 1 0x1000) := ⟨j38.1, by decide +kernel⟩
def j40 : Cert (B12 1 0x2000) := ⟨j39.1, by decide +kernel⟩
def j41 : Cert (B12 1 0x20000) := ⟨j40.1, by decide +kernel⟩
def j42 : Cert (B12 1 0x40000) := ⟨j41.1, by decide +kernel⟩
def j43 : Cert (B12 1 0x80000) := ⟨j42.1, by decide +kernel⟩
def j44 : Cert (B12 1 0x1000000) := ⟨j43.1, by decide +kernel⟩
def j45 : Cert (B12 1 0x2000000) := ⟨j44.1, by decide +kernel⟩
def j46 : Cert (B12 1 0x4000000) := ⟨j45.1, by decide +kernel⟩
def j47 : Cert (B12 1 0x20000000) := ⟨j46.1, by decide +kernel⟩
def j48 : Cert (B12 1 0x1d8f1c5f0) := ⟨j47.1, by decide +kernel⟩
def j49 : Cert (M12 1 0) := ⟨j48.1, by decide +kernel⟩
def j50 : Cert (M12 1 1) := ⟨j49.1, by decide +kernel⟩
def j51 : Cert (M12 1 2) := ⟨j50.1, by decide +kernel⟩
def j52 : Cert (M12 1 3) := ⟨j51.1, by decide +kernel⟩
def j53 : Cert (M12 1 4) := ⟨j52.1, by decide +kernel⟩
def j54 : Cert (M12 1 5) := ⟨j53.1, by decide +kernel⟩
def j55 : Cert (M12 1 6) := ⟨j54.1, by decide +kernel⟩
def j56 : Cert (M12 1 7) := ⟨j55.1, by decide +kernel⟩
def j57 : Cert (M12 1 8) := ⟨j56.1, by decide +kernel⟩
def j58 : Cert (M12 1 9) := ⟨j57.1, by decide +kernel⟩
def j59 : Cert (M12 1 10) := ⟨j58.1, by decide +kernel⟩
def j60 : Cert (M12 1 11) := ⟨j59.1, by decide +kernel⟩
def j61 : Cert (M 1 1 12) := ⟨j60.1, by decide +kernel⟩
def j62 : Cert (M 2 1 12) := ⟨j61.1, by decide +kernel⟩
def j63 : Cert (M 1 1 13) := ⟨j62.1, by decide +kernel⟩
def j64 : Cert (M 2 1 13) := ⟨j63.1, by decide +kernel⟩
def j65 : Cert (M12 1 14) := ⟨j64.1, by decide +kernel⟩
def j66 : Cert (M12 1 15) := ⟨j65.1, by decide +kernel⟩
def v1_1 : Cert (continuation 1 1) := ⟨j66.1, look1FullJoin (joinB 1 1 (lf j32.2) (lf j33.2) (lf j34.2) (lf j35.2) j36.2 (lf j38.2) (lf j39.2) (lf j40.2) (lf j41.2) (lf j42.2) (lf j43.2) (lf j44.2) (lf j45.2) (lf j46.2) (lf j47.2) (lf j48.2)) (joinM 1 1 (lf j49.2) (lf j50.2) (lf j51.2) (lf j52.2) (lf j53.2) (lf j54.2) (lf j55.2) (lf j56.2) (lf j57.2) (lf j58.2) (lf j59.2) (lf j60.2) j61.2 j63.2 (lf j65.2) (lf j66.2))⟩
def v2_1 : Cert (continuation 2 1) := ⟨v1_1.1, look1FullJoin (joinB 2 1 (rf j32.2) (rf j33.2) (rf j34.2) (rf j35.2) j37.2 (rf j38.2) (rf j39.2) (rf j40.2) (rf j41.2) (rf j42.2) (rf j43.2) (rf j44.2) (rf j45.2) (rf j46.2) (rf j47.2) (rf j48.2)) (joinM 2 1 (rf j49.2) (rf j50.2) (rf j51.2) (rf j52.2) (rf j53.2) (rf j54.2) (rf j55.2) (rf j56.2) (rf j57.2) (rf j58.2) (rf j59.2) (rf j60.2) j62.2 j64.2 (rf j65.2) (rf j66.2))⟩
def j67 : Cert (B12 2 0x1) := ⟨v2_1.1, by decide +kernel⟩
def j68 : Cert (B12 2 0x2) := ⟨j67.1, by decide +kernel⟩
def j69 : Cert (B12 2 0x4) := ⟨j68.1, by decide +kernel⟩
def j70 : Cert (B 1 2 0x8) := ⟨j69.1, by decide +kernel⟩
def j71 : Cert (B 2 2 0x8) := ⟨j70.1, by decide +kernel⟩
def j72 : Cert (B12 2 0x200) := ⟨j71.1, by decide +kernel⟩
def j73 : Cert (B12 2 0x800) := ⟨j72.1, by decide +kernel⟩
def j74 : Cert (B12 2 0x1000) := ⟨j73.1, by decide +kernel⟩
def j75 : Cert (B12 2 0x2000) := ⟨j74.1, by decide +kernel⟩
def j76 : Cert (B12 2 0x20000) := ⟨j75.1, by decide +kernel⟩
def j77 : Cert (B12 2 0x40000) := ⟨j76.1, by decide +kernel⟩
def j78 : Cert (B12 2 0x80000) := ⟨j77.1, by decide +kernel⟩
def j79 : Cert (B12 2 0x1000000) := ⟨j78.1, by decide +kernel⟩
def j80 : Cert (B 1 2 0x2000000) := ⟨j79.1, by decide +kernel⟩
def j81 : Cert (B 2 2 0x2000000) := ⟨j80.1, by decide +kernel⟩
def j82 : Cert (B12 2 0x4000000) := ⟨j81.1, by decide +kernel⟩
def j83 : Cert (B12 2 0x20000000) := ⟨j82.1, by decide +kernel⟩
def j84 : Cert (B12 2 0x1d8f1c5f0) := ⟨j83.1, by decide +kernel⟩
def j85 : Cert (M12 2 0) := ⟨j84.1, by decide +kernel⟩
def j86 : Cert (M12 2 1) := ⟨j85.1, by decide +kernel⟩
def j87 : Cert (M12 2 2) := ⟨j86.1, by decide +kernel⟩
def j88 : Cert (M12 2 3) := ⟨j87.1, by decide +kernel⟩
def j89 : Cert (M 1 2 4) := ⟨j88.1, by decide +kernel⟩
def j90 : Cert (M 2 2 4) := ⟨j89.1, by decide +kernel⟩
def j91 : Cert (M12 2 5) := ⟨j90.1, by decide +kernel⟩
def j92 : Cert (M12 2 6) := ⟨j91.1, by decide +kernel⟩
def j93 : Cert (M12 2 7) := ⟨j92.1, by decide +kernel⟩
def j94 : Cert (M12 2 8) := ⟨j93.1, by decide +kernel⟩
def j95 : Cert (M12 2 9) := ⟨j94.1, by decide +kernel⟩
def j96 : Cert (M12 2 10) := ⟨j95.1, by decide +kernel⟩
def j97 : Cert (M12 2 11) := ⟨j96.1, by decide +kernel⟩
def j98 : Cert (M12 2 12) := ⟨j97.1, by decide +kernel⟩
def j99 : Cert (M12 2 13) := ⟨j98.1, by decide +kernel⟩
def j100 : Cert (M12 2 14) := ⟨j99.1, by decide +kernel⟩
def j101 : Cert (M12 2 15) := ⟨j100.1, by decide +kernel⟩
def v1_2 : Cert (continuation 1 2) := ⟨j101.1, look1FullJoin (joinB 1 2 (lf j67.2) (lf j68.2) (lf j69.2) j70.2 (lf j72.2) (lf j73.2) (lf j74.2) (lf j75.2) (lf j76.2) (lf j77.2) (lf j78.2) (lf j79.2) j80.2 (lf j82.2) (lf j83.2) (lf j84.2)) (joinM 1 2 (lf j85.2) (lf j86.2) (lf j87.2) (lf j88.2) j89.2 (lf j91.2) (lf j92.2) (lf j93.2) (lf j94.2) (lf j95.2) (lf j96.2) (lf j97.2) (lf j98.2) (lf j99.2) (lf j100.2) (lf j101.2))⟩
def v2_2 : Cert (continuation 2 2) := ⟨v1_2.1, look1FullJoin (joinB 2 2 (rf j67.2) (rf j68.2) (rf j69.2) j71.2 (rf j72.2) (rf j73.2) (rf j74.2) (rf j75.2) (rf j76.2) (rf j77.2) (rf j78.2) (rf j79.2) j81.2 (rf j82.2) (rf j83.2) (rf j84.2)) (joinM 2 2 (rf j85.2) (rf j86.2) (rf j87.2) (rf j88.2) j90.2 (rf j91.2) (rf j92.2) (rf j93.2) (rf j94.2) (rf j95.2) (rf j96.2) (rf j97.2) (rf j98.2) (rf j99.2) (rf j100.2) (rf j101.2))⟩
def j102 : Cert (B12 3 0x1) := ⟨v2_2.1, by decide +kernel⟩
def j103 : Cert (B12 3 0x2) := ⟨j102.1, by decide +kernel⟩
def j104 : Cert (B12 3 0x4) := ⟨j103.1, by decide +kernel⟩
def j105 : Cert (B12 3 0x8) := ⟨j104.1, by decide +kernel⟩
def j106 : Cert (B 1 3 0x200) := ⟨j105.1, by decide +kernel⟩
def j107 : Cert (B 2 3 0x200) := ⟨j106.1, by decide +kernel⟩
def j108 : Cert (B12 3 0x800) := ⟨j107.1, by decide +kernel⟩
def j109 : Cert (B 1 3 0x1000) := ⟨j108.1, by decide +kernel⟩
def j110 : Cert (B 2 3 0x1000) := ⟨j109.1, by decide +kernel⟩
def j111 : Cert (B12 3 0x2000) := ⟨j110.1, by decide +kernel⟩
def j112 : Cert (B12 3 0x20000) := ⟨j111.1, by decide +kernel⟩
def j113 : Cert (B12 3 0x40000) := ⟨j112.1, by decide +kernel⟩
def j114 : Cert (B12 3 0x80000) := ⟨j113.1, by decide +kernel⟩
def j115 : Cert (B12 3 0x1000000) := ⟨j114.1, by decide +kernel⟩
def j116 : Cert (B 1 3 0x2000000) := ⟨j115.1, by decide +kernel⟩
def j117 : Cert (B 2 3 0x2000000) := ⟨j116.1, by decide +kernel⟩
def j118 : Cert (B12 3 0x4000000) := ⟨j117.1, by decide +kernel⟩
def j119 : Cert (B12 3 0x20000000) := ⟨j118.1, by decide +kernel⟩
def j120 : Cert (B12 3 0x1d8f1c5f0) := ⟨j119.1, by decide +kernel⟩
def j121 : Cert (M12 3 0) := ⟨j120.1, by decide +kernel⟩
def j122 : Cert (M12 3 1) := ⟨j121.1, by decide +kernel⟩
def j123 : Cert (M12 3 2) := ⟨j122.1, by decide +kernel⟩
def j124 : Cert (M12 3 3) := ⟨j123.1, by decide +kernel⟩
def j125 : Cert (M12 3 4) := ⟨j124.1, by decide +kernel⟩
def j126 : Cert (M12 3 5) := ⟨j125.1, by decide +kernel⟩
def j127 : Cert (M12 3 6) := ⟨j126.1, by decide +kernel⟩
def j128 : Cert (M12 3 7) := ⟨j127.1, by decide +kernel⟩
def j129 : Cert (M12 3 8) := ⟨j128.1, by decide +kernel⟩
def j130 : Cert (M12 3 9) := ⟨j129.1, by decide +kernel⟩
def j131 : Cert (M 1 3 10) := ⟨j130.1, by decide +kernel⟩
def j132 : Cert (M 2 3 10) := ⟨j131.1, by decide +kernel⟩
def j133 : Cert (M12 3 11) := ⟨j132.1, by decide +kernel⟩
def j134 : Cert (M12 3 12) := ⟨j133.1, by decide +kernel⟩
def j135 : Cert (M12 3 13) := ⟨j134.1, by decide +kernel⟩
def j136 : Cert (M 1 3 14) := ⟨j135.1, by decide +kernel⟩
def j137 : Cert (M 2 3 14) := ⟨j136.1, by decide +kernel⟩
def j138 : Cert (M12 3 15) := ⟨j137.1, by decide +kernel⟩
def v1_3 : Cert (continuation 1 3) := ⟨j138.1, look1FullJoin (joinB 1 3 (lf j102.2) (lf j103.2) (lf j104.2) (lf j105.2) j106.2 (lf j108.2) j109.2 (lf j111.2) (lf j112.2) (lf j113.2) (lf j114.2) (lf j115.2) j116.2 (lf j118.2) (lf j119.2) (lf j120.2)) (joinM 1 3 (lf j121.2) (lf j122.2) (lf j123.2) (lf j124.2) (lf j125.2) (lf j126.2) (lf j127.2) (lf j128.2) (lf j129.2) (lf j130.2) j131.2 (lf j133.2) (lf j134.2) (lf j135.2) j136.2 (lf j138.2))⟩
def v2_3 : Cert (continuation 2 3) := ⟨v1_3.1, look1FullJoin (joinB 2 3 (rf j102.2) (rf j103.2) (rf j104.2) (rf j105.2) j107.2 (rf j108.2) j110.2 (rf j111.2) (rf j112.2) (rf j113.2) (rf j114.2) (rf j115.2) j117.2 (rf j118.2) (rf j119.2) (rf j120.2)) (joinM 2 3 (rf j121.2) (rf j122.2) (rf j123.2) (rf j124.2) (rf j125.2) (rf j126.2) (rf j127.2) (rf j128.2) (rf j129.2) (rf j130.2) j132.2 (rf j133.2) (rf j134.2) (rf j135.2) j137.2 (rf j138.2))⟩
def j139 : Cert (B12 4 0x1) := ⟨v2_3.1, by decide +kernel⟩
def j140 : Cert (B12 4 0x2) := ⟨j139.1, by decide +kernel⟩
def j141 : Cert (B12 4 0x4) := ⟨j140.1, by decide +kernel⟩
def j142 : Cert (B12 4 0x8) := ⟨j141.1, by decide +kernel⟩
def j143 : Cert (B12 4 0x200) := ⟨j142.1, by decide +kernel⟩
def j144 : Cert (B12 4 0x800) := ⟨j143.1, by decide +kernel⟩
def j145 : Cert (B12 4 0x1000) := ⟨j144.1, by decide +kernel⟩
def j146 : Cert (B12 4 0x2000) := ⟨j145.1, by decide +kernel⟩
def j147 : Cert (B12 4 0x20000) := ⟨j146.1, by decide +kernel⟩
def j148 : Cert (B12 4 0x40000) := ⟨j147.1, by decide +kernel⟩
def j149 : Cert (B12 4 0x80000) := ⟨j148.1, by decide +kernel⟩
def j150 : Cert (B12 4 0x1000000) := ⟨j149.1, by decide +kernel⟩
def j151 : Cert (B12 4 0x2000000) := ⟨j150.1, by decide +kernel⟩
def j152 : Cert (B12 4 0x4000000) := ⟨j151.1, by decide +kernel⟩
def j153 : Cert (B12 4 0x20000000) := ⟨j152.1, by decide +kernel⟩
def j154 : Cert (B12 4 0x1d8f1c5f0) := ⟨j153.1, by decide +kernel⟩
def j155 : Cert (M12 4 0) := ⟨j154.1, by decide +kernel⟩
def j156 : Cert (M12 4 1) := ⟨j155.1, by decide +kernel⟩
def j157 : Cert (M12 4 2) := ⟨j156.1, by decide +kernel⟩
def j158 : Cert (M12 4 3) := ⟨j157.1, by decide +kernel⟩
def j159 : Cert (M12 4 4) := ⟨j158.1, by decide +kernel⟩
def j160 : Cert (M12 4 5) := ⟨j159.1, by decide +kernel⟩
def j161 : Cert (M12 4 6) := ⟨j160.1, by decide +kernel⟩
def j162 : Cert (M12 4 7) := ⟨j161.1, by decide +kernel⟩
def j163 : Cert (M12 4 8) := ⟨j162.1, by decide +kernel⟩
def j164 : Cert (M12 4 9) := ⟨j163.1, by decide +kernel⟩
def j165 : Cert (M12 4 10) := ⟨j164.1, by decide +kernel⟩
def j166 : Cert (M12 4 11) := ⟨j165.1, by decide +kernel⟩
def j167 : Cert (M12 4 12) := ⟨j166.1, by decide +kernel⟩
def j168 : Cert (M12 4 13) := ⟨j167.1, by decide +kernel⟩
def j169 : Cert (M12 4 14) := ⟨j168.1, by decide +kernel⟩
def j170 : Cert (M12 4 15) := ⟨j169.1, by decide +kernel⟩
def v1_4 : Cert (continuation 1 4) := ⟨j170.1, look1FullJoin (joinB 1 4 (lf j139.2) (lf j140.2) (lf j141.2) (lf j142.2) (lf j143.2) (lf j144.2) (lf j145.2) (lf j146.2) (lf j147.2) (lf j148.2) (lf j149.2) (lf j150.2) (lf j151.2) (lf j152.2) (lf j153.2) (lf j154.2)) (joinM 1 4 (lf j155.2) (lf j156.2) (lf j157.2) (lf j158.2) (lf j159.2) (lf j160.2) (lf j161.2) (lf j162.2) (lf j163.2) (lf j164.2) (lf j165.2) (lf j166.2) (lf j167.2) (lf j168.2) (lf j169.2) (lf j170.2))⟩
def v2_4 : Cert (continuation 2 4) := ⟨v1_4.1, look1FullJoin (joinB 2 4 (rf j139.2) (rf j140.2) (rf j141.2) (rf j142.2) (rf j143.2) (rf j144.2) (rf j145.2) (rf j146.2) (rf j147.2) (rf j148.2) (rf j149.2) (rf j150.2) (rf j151.2) (rf j152.2) (rf j153.2) (rf j154.2)) (joinM 2 4 (rf j155.2) (rf j156.2) (rf j157.2) (rf j158.2) (rf j159.2) (rf j160.2) (rf j161.2) (rf j162.2) (rf j163.2) (rf j164.2) (rf j165.2) (rf j166.2) (rf j167.2) (rf j168.2) (rf j169.2) (rf j170.2))⟩
def j171 : Cert (B12 5 0x1) := ⟨v2_4.1, by decide +kernel⟩
def j172 : Cert (B12 5 0x2) := ⟨j171.1, by decide +kernel⟩
def j173 : Cert (B12 5 0x4) := ⟨j172.1, by decide +kernel⟩
def j174 : Cert (B 1 5 0x8) := ⟨j173.1, by decide +kernel⟩
def j175 : Cert (B 2 5 0x8) := ⟨j174.1, by decide +kernel⟩
def j176 : Cert (B 1 5 0x200) := ⟨j175.1, by decide +kernel⟩
def j177 : Cert (B 2 5 0x200) := ⟨j176.1, by decide +kernel⟩
def j178 : Cert (B 1 5 0x800) := ⟨j177.1, by decide +kernel⟩
def j179 : Cert (B 2 5 0x800) := ⟨j178.1, by decide +kernel⟩
def j180 : Cert (B12 5 0x1000) := ⟨j179.1, by decide +kernel⟩
def j181 : Cert (B12 5 0x2000) := ⟨j180.1, by decide +kernel⟩
def j182 : Cert (B12 5 0x20000) := ⟨j181.1, by decide +kernel⟩
def j183 : Cert (B12 5 0x40000) := ⟨j182.1, by decide +kernel⟩
def j184 : Cert (B12 5 0x80000) := ⟨j183.1, by decide +kernel⟩
def j185 : Cert (B 1 5 0x1000000) := ⟨j184.1, by decide +kernel⟩
def j186 : Cert (B 2 5 0x1000000) := ⟨j185.1, by decide +kernel⟩
def j187 : Cert (B12 5 0x2000000) := ⟨j186.1, by decide +kernel⟩
def j188 : Cert (B12 5 0x4000000) := ⟨j187.1, by decide +kernel⟩
def j189 : Cert (B12 5 0x20000000) := ⟨j188.1, by decide +kernel⟩
def j190 : Cert (B12 5 0x1d8f1c5f0) := ⟨j189.1, by decide +kernel⟩
def j191 : Cert (M12 5 0) := ⟨j190.1, by decide +kernel⟩
def j192 : Cert (M 1 5 1) := ⟨j191.1, by decide +kernel⟩
def j193 : Cert (M 2 5 1) := ⟨j192.1, by decide +kernel⟩
def j194 : Cert (M12 5 2) := ⟨j193.1, by decide +kernel⟩
def j195 : Cert (M12 5 3) := ⟨j194.1, by decide +kernel⟩
def j196 : Cert (M 1 5 4) := ⟨j195.1, by decide +kernel⟩
def j197 : Cert (M 2 5 4) := ⟨j196.1, by decide +kernel⟩
def j198 : Cert (M12 5 5) := ⟨j197.1, by decide +kernel⟩
def j199 : Cert (M12 5 6) := ⟨j198.1, by decide +kernel⟩
def j200 : Cert (M12 5 7) := ⟨j199.1, by decide +kernel⟩
def j201 : Cert (M12 5 8) := ⟨j200.1, by decide +kernel⟩
def j202 : Cert (M12 5 9) := ⟨j201.1, by decide +kernel⟩
def j203 : Cert (M 1 5 10) := ⟨j202.1, by decide +kernel⟩
def j204 : Cert (M 2 5 10) := ⟨j203.1, by decide +kernel⟩
def j205 : Cert (M 1 5 11) := ⟨j204.1, by decide +kernel⟩
def j206 : Cert (M 2 5 11) := ⟨j205.1, by decide +kernel⟩
def j207 : Cert (M12 5 12) := ⟨j206.1, by decide +kernel⟩
def j208 : Cert (M12 5 13) := ⟨j207.1, by decide +kernel⟩
def j209 : Cert (M12 5 14) := ⟨j208.1, by decide +kernel⟩
def j210 : Cert (M12 5 15) := ⟨j209.1, by decide +kernel⟩
def v1_5 : Cert (continuation 1 5) := ⟨j210.1, look1FullJoin (joinB 1 5 (lf j171.2) (lf j172.2) (lf j173.2) j174.2 j176.2 j178.2 (lf j180.2) (lf j181.2) (lf j182.2) (lf j183.2) (lf j184.2) j185.2 (lf j187.2) (lf j188.2) (lf j189.2) (lf j190.2)) (joinM 1 5 (lf j191.2) j192.2 (lf j194.2) (lf j195.2) j196.2 (lf j198.2) (lf j199.2) (lf j200.2) (lf j201.2) (lf j202.2) j203.2 j205.2 (lf j207.2) (lf j208.2) (lf j209.2) (lf j210.2))⟩
def v2_5 : Cert (continuation 2 5) := ⟨v1_5.1, look1FullJoin (joinB 2 5 (rf j171.2) (rf j172.2) (rf j173.2) j175.2 j177.2 j179.2 (rf j180.2) (rf j181.2) (rf j182.2) (rf j183.2) (rf j184.2) j186.2 (rf j187.2) (rf j188.2) (rf j189.2) (rf j190.2)) (joinM 2 5 (rf j191.2) j193.2 (rf j194.2) (rf j195.2) j197.2 (rf j198.2) (rf j199.2) (rf j200.2) (rf j201.2) (rf j202.2) j204.2 j206.2 (rf j207.2) (rf j208.2) (rf j209.2) (rf j210.2))⟩
def j211 : Cert (B12 6 0x1) := ⟨v2_5.1, by decide +kernel⟩
def j212 : Cert (B 1 6 0x2) := ⟨j211.1, by decide +kernel⟩
def j213 : Cert (B 2 6 0x2) := ⟨j212.1, by decide +kernel⟩
def j214 : Cert (B12 6 0x4) := ⟨j213.1, by decide +kernel⟩
def j215 : Cert (B12 6 0x8) := ⟨j214.1, by decide +kernel⟩
def j216 : Cert (B 1 6 0x200) := ⟨j215.1, by decide +kernel⟩
def j217 : Cert (B 2 6 0x200) := ⟨j216.1, by decide +kernel⟩
def j218 : Cert (B12 6 0x800) := ⟨j217.1, by decide +kernel⟩
def j219 : Cert (B12 6 0x1000) := ⟨j218.1, by decide +kernel⟩
def j220 : Cert (B12 6 0x2000) := ⟨j219.1, by decide +kernel⟩
def j221 : Cert (B 1 6 0x20000) := ⟨j220.1, by decide +kernel⟩
def j222 : Cert (B 2 6 0x20000) := ⟨j221.1, by decide +kernel⟩
def j223 : Cert (B12 6 0x40000) := ⟨j222.1, by decide +kernel⟩
def j224 : Cert (B12 6 0x80000) := ⟨j223.1, by decide +kernel⟩
def j225 : Cert (B12 6 0x1000000) := ⟨j224.1, by decide +kernel⟩
def j226 : Cert (B 1 6 0x2000000) := ⟨j225.1, by decide +kernel⟩
def j227 : Cert (B 2 6 0x2000000) := ⟨j226.1, by decide +kernel⟩
def j228 : Cert (B12 6 0x4000000) := ⟨j227.1, by decide +kernel⟩
def j229 : Cert (B12 6 0x20000000) := ⟨j228.1, by decide +kernel⟩
def j230 : Cert (B12 6 0x1d8f1c5f0) := ⟨j229.1, by decide +kernel⟩
def j231 : Cert (M12 6 0) := ⟨j230.1, by decide +kernel⟩
def j232 : Cert (M12 6 1) := ⟨j231.1, by decide +kernel⟩
def j233 : Cert (M12 6 2) := ⟨j232.1, by decide +kernel⟩
def j234 : Cert (M12 6 3) := ⟨j233.1, by decide +kernel⟩
def j235 : Cert (M12 6 4) := ⟨j234.1, by decide +kernel⟩
def j236 : Cert (M 1 6 5) := ⟨j235.1, by decide +kernel⟩
def j237 : Cert (M 2 6 5) := ⟨j236.1, by decide +kernel⟩
def j238 : Cert (M12 6 6) := ⟨j237.1, by decide +kernel⟩
def j239 : Cert (M12 6 7) := ⟨j238.1, by decide +kernel⟩
def j240 : Cert (M12 6 8) := ⟨j239.1, by decide +kernel⟩
def j241 : Cert (M12 6 9) := ⟨j240.1, by decide +kernel⟩
def j242 : Cert (M12 6 10) := ⟨j241.1, by decide +kernel⟩
def j243 : Cert (M12 6 11) := ⟨j242.1, by decide +kernel⟩
def j244 : Cert (M12 6 12) := ⟨j243.1, by decide +kernel⟩
def j245 : Cert (M12 6 13) := ⟨j244.1, by decide +kernel⟩
def j246 : Cert (M 1 6 14) := ⟨j245.1, by decide +kernel⟩
def j247 : Cert (M 2 6 14) := ⟨j246.1, by decide +kernel⟩
def j248 : Cert (M12 6 15) := ⟨j247.1, by decide +kernel⟩
def v1_6 : Cert (continuation 1 6) := ⟨j248.1, look1FullJoin (joinB 1 6 (lf j211.2) j212.2 (lf j214.2) (lf j215.2) j216.2 (lf j218.2) (lf j219.2) (lf j220.2) j221.2 (lf j223.2) (lf j224.2) (lf j225.2) j226.2 (lf j228.2) (lf j229.2) (lf j230.2)) (joinM 1 6 (lf j231.2) (lf j232.2) (lf j233.2) (lf j234.2) (lf j235.2) j236.2 (lf j238.2) (lf j239.2) (lf j240.2) (lf j241.2) (lf j242.2) (lf j243.2) (lf j244.2) (lf j245.2) j246.2 (lf j248.2))⟩
def v2_6 : Cert (continuation 2 6) := ⟨v1_6.1, look1FullJoin (joinB 2 6 (rf j211.2) j213.2 (rf j214.2) (rf j215.2) j217.2 (rf j218.2) (rf j219.2) (rf j220.2) j222.2 (rf j223.2) (rf j224.2) (rf j225.2) j227.2 (rf j228.2) (rf j229.2) (rf j230.2)) (joinM 2 6 (rf j231.2) (rf j232.2) (rf j233.2) (rf j234.2) (rf j235.2) j237.2 (rf j238.2) (rf j239.2) (rf j240.2) (rf j241.2) (rf j242.2) (rf j243.2) (rf j244.2) (rf j245.2) j247.2 (rf j248.2))⟩
def j249 : Cert (B12 7 0x1) := ⟨v2_6.1, by decide +kernel⟩
def j250 : Cert (B12 7 0x2) := ⟨j249.1, by decide +kernel⟩
def j251 : Cert (B12 7 0x4) := ⟨j250.1, by decide +kernel⟩
def j252 : Cert (B12 7 0x8) := ⟨j251.1, by decide +kernel⟩
def j253 : Cert (B12 7 0x200) := ⟨j252.1, by decide +kernel⟩
def j254 : Cert (B12 7 0x800) := ⟨j253.1, by decide +kernel⟩
def j255 : Cert (B12 7 0x1000) := ⟨j254.1, by decide +kernel⟩
def j256 : Cert (B12 7 0x2000) := ⟨j255.1, by decide +kernel⟩
def j257 : Cert (B12 7 0x20000) := ⟨j256.1, by decide +kernel⟩
def j258 : Cert (B12 7 0x40000) := ⟨j257.1, by decide +kernel⟩
def j259 : Cert (B12 7 0x80000) := ⟨j258.1, by decide +kernel⟩
def j260 : Cert (B12 7 0x1000000) := ⟨j259.1, by decide +kernel⟩
def j261 : Cert (B12 7 0x2000000) := ⟨j260.1, by decide +kernel⟩
def j262 : Cert (B12 7 0x4000000) := ⟨j261.1, by decide +kernel⟩
def j263 : Cert (B12 7 0x20000000) := ⟨j262.1, by decide +kernel⟩
def j264 : Cert (B12 7 0x1d8f1c5f0) := ⟨j263.1, by decide +kernel⟩
def j265 : Cert (M12 7 0) := ⟨j264.1, by decide +kernel⟩
def j266 : Cert (M12 7 1) := ⟨j265.1, by decide +kernel⟩
def j267 : Cert (M12 7 2) := ⟨j266.1, by decide +kernel⟩
def j268 : Cert (M12 7 3) := ⟨j267.1, by decide +kernel⟩
def j269 : Cert (M12 7 4) := ⟨j268.1, by decide +kernel⟩
def j270 : Cert (M12 7 5) := ⟨j269.1, by decide +kernel⟩
def j271 : Cert (M12 7 6) := ⟨j270.1, by decide +kernel⟩
def j272 : Cert (M12 7 7) := ⟨j271.1, by decide +kernel⟩
def j273 : Cert (M12 7 8) := ⟨j272.1, by decide +kernel⟩
def j274 : Cert (M12 7 9) := ⟨j273.1, by decide +kernel⟩
def j275 : Cert (M12 7 10) := ⟨j274.1, by decide +kernel⟩
def j276 : Cert (M12 7 11) := ⟨j275.1, by decide +kernel⟩
def j277 : Cert (M 1 7 12) := ⟨j276.1, by decide +kernel⟩
def j278 : Cert (M 2 7 12) := ⟨j277.1, by decide +kernel⟩
def j279 : Cert (M12 7 13) := ⟨j278.1, by decide +kernel⟩
def j280 : Cert (M12 7 14) := ⟨j279.1, by decide +kernel⟩
def j281 : Cert (M12 7 15) := ⟨j280.1, by decide +kernel⟩
def v1_7 : Cert (continuation 1 7) := ⟨j281.1, look1FullJoin (joinB 1 7 (lf j249.2) (lf j250.2) (lf j251.2) (lf j252.2) (lf j253.2) (lf j254.2) (lf j255.2) (lf j256.2) (lf j257.2) (lf j258.2) (lf j259.2) (lf j260.2) (lf j261.2) (lf j262.2) (lf j263.2) (lf j264.2)) (joinM 1 7 (lf j265.2) (lf j266.2) (lf j267.2) (lf j268.2) (lf j269.2) (lf j270.2) (lf j271.2) (lf j272.2) (lf j273.2) (lf j274.2) (lf j275.2) (lf j276.2) j277.2 (lf j279.2) (lf j280.2) (lf j281.2))⟩
def v2_7 : Cert (continuation 2 7) := ⟨v1_7.1, look1FullJoin (joinB 2 7 (rf j249.2) (rf j250.2) (rf j251.2) (rf j252.2) (rf j253.2) (rf j254.2) (rf j255.2) (rf j256.2) (rf j257.2) (rf j258.2) (rf j259.2) (rf j260.2) (rf j261.2) (rf j262.2) (rf j263.2) (rf j264.2)) (joinM 2 7 (rf j265.2) (rf j266.2) (rf j267.2) (rf j268.2) (rf j269.2) (rf j270.2) (rf j271.2) (rf j272.2) (rf j273.2) (rf j274.2) (rf j275.2) (rf j276.2) j278.2 (rf j279.2) (rf j280.2) (rf j281.2))⟩
def j282 : Cert (B 1 8 0x1) := ⟨v2_7.1, by decide +kernel⟩
def j283 : Cert (B 2 8 0x1) := ⟨j282.1, by decide +kernel⟩
def j284 : Cert (B 1 8 0x2) := ⟨j283.1, by decide +kernel⟩
def j285 : Cert (B 2 8 0x2) := ⟨j284.1, by decide +kernel⟩
def j286 : Cert (B12 8 0x4) := ⟨j285.1, by decide +kernel⟩
def j287 : Cert (B 1 8 0x8) := ⟨j286.1, by decide +kernel⟩
def j288 : Cert (B 2 8 0x8) := ⟨j287.1, by decide +kernel⟩
def j289 : Cert (B12 8 0x200) := ⟨j288.1, by decide +kernel⟩
def j290 : Cert (B12 8 0x800) := ⟨j289.1, by decide +kernel⟩
def j291 : Cert (B 1 8 0x1000) := ⟨j290.1, by decide +kernel⟩
def j292 : Cert (B 2 8 0x1000) := ⟨j291.1, by decide +kernel⟩
def j293 : Cert (B12 8 0x2000) := ⟨j292.1, by decide +kernel⟩
def j294 : Cert (B12 8 0x20000) := ⟨j293.1, by decide +kernel⟩
def j295 : Cert (B12 8 0x40000) := ⟨j294.1, by decide +kernel⟩
def j296 : Cert (B12 8 0x80000) := ⟨j295.1, by decide +kernel⟩
def j297 : Cert (B 1 8 0x1000000) := ⟨j296.1, by decide +kernel⟩
def j298 : Cert (B 2 8 0x1000000) := ⟨j297.1, by decide +kernel⟩
def j299 : Cert (B 1 8 0x2000000) := ⟨j298.1, by decide +kernel⟩
def j300 : Cert (B 2 8 0x2000000) := ⟨j299.1, by decide +kernel⟩
def j301 : Cert (B12 8 0x4000000) := ⟨j300.1, by decide +kernel⟩
def j302 : Cert (B12 8 0x20000000) := ⟨j301.1, by decide +kernel⟩
def j303 : Cert (B12 8 0x1d8f1c5f0) := ⟨j302.1, by decide +kernel⟩
def j304 : Cert (M 1 8 0) := ⟨j303.1, by decide +kernel⟩
def j305 : Cert (M 2 8 0) := ⟨j304.1, by decide +kernel⟩
def j306 : Cert (M12 8 1) := ⟨j305.1, by decide +kernel⟩
def j307 : Cert (M 1 8 2) := ⟨j306.1, by decide +kernel⟩
def j308 : Cert (M 2 8 2) := ⟨j307.1, by decide +kernel⟩
def j309 : Cert (M12 8 3) := ⟨j308.1, by decide +kernel⟩
def j310 : Cert (M12 8 4) := ⟨j309.1, by decide +kernel⟩
def j311 : Cert (M12 8 5) := ⟨j310.1, by decide +kernel⟩
def j312 : Cert (M12 8 6) := ⟨j311.1, by decide +kernel⟩
def j313 : Cert (M12 8 7) := ⟨j312.1, by decide +kernel⟩
def j314 : Cert (M12 8 8) := ⟨j313.1, by decide +kernel⟩
def j315 : Cert (M12 8 9) := ⟨j314.1, by decide +kernel⟩
def j316 : Cert (M12 8 10) := ⟨j315.1, by decide +kernel⟩
def j317 : Cert (M12 8 11) := ⟨j316.1, by decide +kernel⟩
def j318 : Cert (M 1 8 12) := ⟨j317.1, by decide +kernel⟩
def j319 : Cert (M 2 8 12) := ⟨j318.1, by decide +kernel⟩
def j320 : Cert (M12 8 13) := ⟨j319.1, by decide +kernel⟩
def j321 : Cert (M 1 8 14) := ⟨j320.1, by decide +kernel⟩
def j322 : Cert (M 2 8 14) := ⟨j321.1, by decide +kernel⟩
def j323 : Cert (M 1 8 15) := ⟨j322.1, by decide +kernel⟩
def j324 : Cert (M 2 8 15) := ⟨j323.1, by decide +kernel⟩
def v1_8 : Cert (continuation 1 8) := ⟨j324.1, look1FullJoin (joinB 1 8 j282.2 j284.2 (lf j286.2) j287.2 (lf j289.2) (lf j290.2) j291.2 (lf j293.2) (lf j294.2) (lf j295.2) (lf j296.2) j297.2 j299.2 (lf j301.2) (lf j302.2) (lf j303.2)) (joinM 1 8 j304.2 (lf j306.2) j307.2 (lf j309.2) (lf j310.2) (lf j311.2) (lf j312.2) (lf j313.2) (lf j314.2) (lf j315.2) (lf j316.2) (lf j317.2) j318.2 (lf j320.2) j321.2 j323.2)⟩
def v2_8 : Cert (continuation 2 8) := ⟨v1_8.1, look1FullJoin (joinB 2 8 j283.2 j285.2 (rf j286.2) j288.2 (rf j289.2) (rf j290.2) j292.2 (rf j293.2) (rf j294.2) (rf j295.2) (rf j296.2) j298.2 j300.2 (rf j301.2) (rf j302.2) (rf j303.2)) (joinM 2 8 j305.2 (rf j306.2) j308.2 (rf j309.2) (rf j310.2) (rf j311.2) (rf j312.2) (rf j313.2) (rf j314.2) (rf j315.2) (rf j316.2) (rf j317.2) j319.2 (rf j320.2) j322.2 j324.2)⟩
def j325 : Cert (B12 9 0x1) := ⟨v2_8.1, by decide +kernel⟩
def j326 : Cert (B12 9 0x2) := ⟨j325.1, by decide +kernel⟩
def j327 : Cert (B12 9 0x4) := ⟨j326.1, by decide +kernel⟩
def j328 : Cert (B12 9 0x8) := ⟨j327.1, by decide +kernel⟩
def j329 : Cert (B12 9 0x200) := ⟨j328.1, by decide +kernel⟩
def j330 : Cert (B12 9 0x800) := ⟨j329.1, by decide +kernel⟩
def j331 : Cert (B12 9 0x1000) := ⟨j330.1, by decide +kernel⟩
def j332 : Cert (B12 9 0x2000) := ⟨j331.1, by decide +kernel⟩
def j333 : Cert (B12 9 0x20000) := ⟨j332.1, by decide +kernel⟩
def j334 : Cert (B12 9 0x40000) := ⟨j333.1, by decide +kernel⟩
def j335 : Cert (B12 9 0x80000) := ⟨j334.1, by decide +kernel⟩
def j336 : Cert (B12 9 0x1000000) := ⟨j335.1, by decide +kernel⟩
def j337 : Cert (B12 9 0x2000000) := ⟨j336.1, by decide +kernel⟩
def j338 : Cert (B12 9 0x4000000) := ⟨j337.1, by decide +kernel⟩
def j339 : Cert (B12 9 0x20000000) := ⟨j338.1, by decide +kernel⟩
def j340 : Cert (B12 9 0x1d8f1c5f0) := ⟨j339.1, by decide +kernel⟩
def j341 : Cert (M12 9 0) := ⟨j340.1, by decide +kernel⟩
def j342 : Cert (M12 9 1) := ⟨j341.1, by decide +kernel⟩
def j343 : Cert (M12 9 2) := ⟨j342.1, by decide +kernel⟩
def j344 : Cert (M12 9 3) := ⟨j343.1, by decide +kernel⟩
def j345 : Cert (M12 9 4) := ⟨j344.1, by decide +kernel⟩
def j346 : Cert (M12 9 5) := ⟨j345.1, by decide +kernel⟩
def j347 : Cert (M12 9 6) := ⟨j346.1, by decide +kernel⟩
def j348 : Cert (M12 9 7) := ⟨j347.1, by decide +kernel⟩
def j349 : Cert (M12 9 8) := ⟨j348.1, by decide +kernel⟩
def j350 : Cert (M12 9 9) := ⟨j349.1, by decide +kernel⟩
def j351 : Cert (M12 9 10) := ⟨j350.1, by decide +kernel⟩
def j352 : Cert (M12 9 11) := ⟨j351.1, by decide +kernel⟩
def j353 : Cert (M12 9 12) := ⟨j352.1, by decide +kernel⟩
def j354 : Cert (M12 9 13) := ⟨j353.1, by decide +kernel⟩
def j355 : Cert (M12 9 14) := ⟨j354.1, by decide +kernel⟩
def j356 : Cert (M12 9 15) := ⟨j355.1, by decide +kernel⟩
def v1_9 : Cert (continuation 1 9) := ⟨j356.1, look1FullJoin (joinB 1 9 (lf j325.2) (lf j326.2) (lf j327.2) (lf j328.2) (lf j329.2) (lf j330.2) (lf j331.2) (lf j332.2) (lf j333.2) (lf j334.2) (lf j335.2) (lf j336.2) (lf j337.2) (lf j338.2) (lf j339.2) (lf j340.2)) (joinM 1 9 (lf j341.2) (lf j342.2) (lf j343.2) (lf j344.2) (lf j345.2) (lf j346.2) (lf j347.2) (lf j348.2) (lf j349.2) (lf j350.2) (lf j351.2) (lf j352.2) (lf j353.2) (lf j354.2) (lf j355.2) (lf j356.2))⟩
def v2_9 : Cert (continuation 2 9) := ⟨v1_9.1, look1FullJoin (joinB 2 9 (rf j325.2) (rf j326.2) (rf j327.2) (rf j328.2) (rf j329.2) (rf j330.2) (rf j331.2) (rf j332.2) (rf j333.2) (rf j334.2) (rf j335.2) (rf j336.2) (rf j337.2) (rf j338.2) (rf j339.2) (rf j340.2)) (joinM 2 9 (rf j341.2) (rf j342.2) (rf j343.2) (rf j344.2) (rf j345.2) (rf j346.2) (rf j347.2) (rf j348.2) (rf j349.2) (rf j350.2) (rf j351.2) (rf j352.2) (rf j353.2) (rf j354.2) (rf j355.2) (rf j356.2))⟩
def j357 : Cert (B12 10 0x1) := ⟨v2_9.1, by decide +kernel⟩
def j358 : Cert (B12 10 0x2) := ⟨j357.1, by decide +kernel⟩
def j359 : Cert (B12 10 0x4) := ⟨j358.1, by decide +kernel⟩
def j360 : Cert (B12 10 0x8) := ⟨j359.1, by decide +kernel⟩
def j361 : Cert (B12 10 0x200) := ⟨j360.1, by decide +kernel⟩
def j362 : Cert (B12 10 0x800) := ⟨j361.1, by decide +kernel⟩
def j363 : Cert (B12 10 0x1000) := ⟨j362.1, by decide +kernel⟩
def j364 : Cert (B12 10 0x2000) := ⟨j363.1, by decide +kernel⟩
def j365 : Cert (B12 10 0x20000) := ⟨j364.1, by decide +kernel⟩
def j366 : Cert (B12 10 0x40000) := ⟨j365.1, by decide +kernel⟩
def j367 : Cert (B12 10 0x80000) := ⟨j366.1, by decide +kernel⟩
def j368 : Cert (B12 10 0x1000000) := ⟨j367.1, by decide +kernel⟩
def j369 : Cert (B12 10 0x2000000) := ⟨j368.1, by decide +kernel⟩
def j370 : Cert (B12 10 0x4000000) := ⟨j369.1, by decide +kernel⟩
def j371 : Cert (B12 10 0x20000000) := ⟨j370.1, by decide +kernel⟩
def j372 : Cert (B12 10 0x1d8f1c5f0) := ⟨j371.1, by decide +kernel⟩
def j373 : Cert (M12 10 0) := ⟨j372.1, by decide +kernel⟩
def j374 : Cert (M12 10 1) := ⟨j373.1, by decide +kernel⟩
def j375 : Cert (M12 10 2) := ⟨j374.1, by decide +kernel⟩
def j376 : Cert (M12 10 3) := ⟨j375.1, by decide +kernel⟩
def j377 : Cert (M12 10 4) := ⟨j376.1, by decide +kernel⟩
def j378 : Cert (M12 10 5) := ⟨j377.1, by decide +kernel⟩
def j379 : Cert (M12 10 6) := ⟨j378.1, by decide +kernel⟩
def j380 : Cert (M12 10 7) := ⟨j379.1, by decide +kernel⟩
def j381 : Cert (M12 10 8) := ⟨j380.1, by decide +kernel⟩
def j382 : Cert (M12 10 9) := ⟨j381.1, by decide +kernel⟩
def j383 : Cert (M12 10 10) := ⟨j382.1, by decide +kernel⟩
def j384 : Cert (M12 10 11) := ⟨j383.1, by decide +kernel⟩
def j385 : Cert (M12 10 12) := ⟨j384.1, by decide +kernel⟩
def j386 : Cert (M12 10 13) := ⟨j385.1, by decide +kernel⟩
def j387 : Cert (M12 10 14) := ⟨j386.1, by decide +kernel⟩
def j388 : Cert (M12 10 15) := ⟨j387.1, by decide +kernel⟩
def v1_10 : Cert (continuation 1 10) := ⟨j388.1, look1FullJoin (joinB 1 10 (lf j357.2) (lf j358.2) (lf j359.2) (lf j360.2) (lf j361.2) (lf j362.2) (lf j363.2) (lf j364.2) (lf j365.2) (lf j366.2) (lf j367.2) (lf j368.2) (lf j369.2) (lf j370.2) (lf j371.2) (lf j372.2)) (joinM 1 10 (lf j373.2) (lf j374.2) (lf j375.2) (lf j376.2) (lf j377.2) (lf j378.2) (lf j379.2) (lf j380.2) (lf j381.2) (lf j382.2) (lf j383.2) (lf j384.2) (lf j385.2) (lf j386.2) (lf j387.2) (lf j388.2))⟩
def v2_10 : Cert (continuation 2 10) := ⟨v1_10.1, look1FullJoin (joinB 2 10 (rf j357.2) (rf j358.2) (rf j359.2) (rf j360.2) (rf j361.2) (rf j362.2) (rf j363.2) (rf j364.2) (rf j365.2) (rf j366.2) (rf j367.2) (rf j368.2) (rf j369.2) (rf j370.2) (rf j371.2) (rf j372.2)) (joinM 2 10 (rf j373.2) (rf j374.2) (rf j375.2) (rf j376.2) (rf j377.2) (rf j378.2) (rf j379.2) (rf j380.2) (rf j381.2) (rf j382.2) (rf j383.2) (rf j384.2) (rf j385.2) (rf j386.2) (rf j387.2) (rf j388.2))⟩
def j389 : Cert (B12 11 0x1) := ⟨v2_10.1, by decide +kernel⟩
def j390 : Cert (B12 11 0x2) := ⟨j389.1, by decide +kernel⟩
def j391 : Cert (B12 11 0x4) := ⟨j390.1, by decide +kernel⟩
def j392 : Cert (B12 11 0x8) := ⟨j391.1, by decide +kernel⟩
def j393 : Cert (B12 11 0x200) := ⟨j392.1, by decide +kernel⟩
def j394 : Cert (B12 11 0x800) := ⟨j393.1, by decide +kernel⟩
def j395 : Cert (B12 11 0x1000) := ⟨j394.1, by decide +kernel⟩
def j396 : Cert (B12 11 0x2000) := ⟨j395.1, by decide +kernel⟩
def j397 : Cert (B12 11 0x20000) := ⟨j396.1, by decide +kernel⟩
def j398 : Cert (B12 11 0x40000) := ⟨j397.1, by decide +kernel⟩
def j399 : Cert (B12 11 0x80000) := ⟨j398.1, by decide +kernel⟩
def j400 : Cert (B12 11 0x1000000) := ⟨j399.1, by decide +kernel⟩
def j401 : Cert (B 1 11 0x2000000) := ⟨j400.1, by decide +kernel⟩
def j402 : Cert (B 2 11 0x2000000) := ⟨j401.1, by decide +kernel⟩
def j403 : Cert (B12 11 0x4000000) := ⟨j402.1, by decide +kernel⟩
def j404 : Cert (B12 11 0x20000000) := ⟨j403.1, by decide +kernel⟩
def j405 : Cert (B12 11 0x1d8f1c5f0) := ⟨j404.1, by decide +kernel⟩
def j406 : Cert (M12 11 0) := ⟨j405.1, by decide +kernel⟩
def j407 : Cert (M12 11 1) := ⟨j406.1, by decide +kernel⟩
def j408 : Cert (M 1 11 2) := ⟨j407.1, by decide +kernel⟩
def j409 : Cert (M 2 11 2) := ⟨j408.1, by decide +kernel⟩
def j410 : Cert (M12 11 3) := ⟨j409.1, by decide +kernel⟩
def j411 : Cert (M12 11 4) := ⟨j410.1, by decide +kernel⟩
def j412 : Cert (M12 11 5) := ⟨j411.1, by decide +kernel⟩
def j413 : Cert (M12 11 6) := ⟨j412.1, by decide +kernel⟩
def j414 : Cert (M12 11 7) := ⟨j413.1, by decide +kernel⟩
def j415 : Cert (M12 11 8) := ⟨j414.1, by decide +kernel⟩
def j416 : Cert (M12 11 9) := ⟨j415.1, by decide +kernel⟩
def j417 : Cert (M12 11 10) := ⟨j416.1, by decide +kernel⟩
def j418 : Cert (M12 11 11) := ⟨j417.1, by decide +kernel⟩
def j419 : Cert (M12 11 12) := ⟨j418.1, by decide +kernel⟩
def j420 : Cert (M12 11 13) := ⟨j419.1, by decide +kernel⟩
def j421 : Cert (M12 11 14) := ⟨j420.1, by decide +kernel⟩
def j422 : Cert (M12 11 15) := ⟨j421.1, by decide +kernel⟩
def v1_11 : Cert (continuation 1 11) := ⟨j422.1, look1FullJoin (joinB 1 11 (lf j389.2) (lf j390.2) (lf j391.2) (lf j392.2) (lf j393.2) (lf j394.2) (lf j395.2) (lf j396.2) (lf j397.2) (lf j398.2) (lf j399.2) (lf j400.2) j401.2 (lf j403.2) (lf j404.2) (lf j405.2)) (joinM 1 11 (lf j406.2) (lf j407.2) j408.2 (lf j410.2) (lf j411.2) (lf j412.2) (lf j413.2) (lf j414.2) (lf j415.2) (lf j416.2) (lf j417.2) (lf j418.2) (lf j419.2) (lf j420.2) (lf j421.2) (lf j422.2))⟩
def v2_11 : Cert (continuation 2 11) := ⟨v1_11.1, look1FullJoin (joinB 2 11 (rf j389.2) (rf j390.2) (rf j391.2) (rf j392.2) (rf j393.2) (rf j394.2) (rf j395.2) (rf j396.2) (rf j397.2) (rf j398.2) (rf j399.2) (rf j400.2) j402.2 (rf j403.2) (rf j404.2) (rf j405.2)) (joinM 2 11 (rf j406.2) (rf j407.2) j409.2 (rf j410.2) (rf j411.2) (rf j412.2) (rf j413.2) (rf j414.2) (rf j415.2) (rf j416.2) (rf j417.2) (rf j418.2) (rf j419.2) (rf j420.2) (rf j421.2) (rf j422.2))⟩
def j423 : Cert (B12 12 0x1) := ⟨v2_11.1, by decide +kernel⟩
def j424 : Cert (B 1 12 0x2) := ⟨j423.1, by decide +kernel⟩
def j425 : Cert (B 2 12 0x2) := ⟨j424.1, by decide +kernel⟩
def j426 : Cert (B12 12 0x4) := ⟨j425.1, by decide +kernel⟩
def j427 : Cert (B12 12 0x8) := ⟨j426.1, by decide +kernel⟩
def j428 : Cert (B 1 12 0x200) := ⟨j427.1, by decide +kernel⟩
def j429 : Cert (B 2 12 0x200) := ⟨j428.1, by decide +kernel⟩
def j430 : Cert (B12 12 0x800) := ⟨j429.1, by decide +kernel⟩
def j431 : Cert (B12 12 0x1000) := ⟨j430.1, by decide +kernel⟩
def j432 : Cert (B12 12 0x2000) := ⟨j431.1, by decide +kernel⟩
def j433 : Cert (B 1 12 0x20000) := ⟨j432.1, by decide +kernel⟩
def j434 : Cert (B 2 12 0x20000) := ⟨j433.1, by decide +kernel⟩
def j435 : Cert (B12 12 0x40000) := ⟨j434.1, by decide +kernel⟩
def j436 : Cert (B 1 12 0x80000) := ⟨j435.1, by decide +kernel⟩
def j437 : Cert (B 2 12 0x80000) := ⟨j436.1, by decide +kernel⟩
def j438 : Cert (B 1 12 0x1000000) := ⟨j437.1, by decide +kernel⟩
def j439 : Cert (B 2 12 0x1000000) := ⟨j438.1, by decide +kernel⟩
def j440 : Cert (B 1 12 0x2000000) := ⟨j439.1, by decide +kernel⟩
def j441 : Cert (B 2 12 0x2000000) := ⟨j440.1, by decide +kernel⟩
def j442 : Cert (B 1 12 0x4000000) := ⟨j441.1, by decide +kernel⟩
def j443 : Cert (B 2 12 0x4000000) := ⟨j442.1, by decide +kernel⟩
def j444 : Cert (B12 12 0x20000000) := ⟨j443.1, by decide +kernel⟩
def j445 : Cert (B12 12 0x1d8f1c5f0) := ⟨j444.1, by decide +kernel⟩
def j446 : Cert (M 1 12 0) := ⟨j445.1, by decide +kernel⟩
def j447 : Cert (M 2 12 0) := ⟨j446.1, by decide +kernel⟩
def j448 : Cert (M12 12 1) := ⟨j447.1, by decide +kernel⟩
def j449 : Cert (M12 12 2) := ⟨j448.1, by decide +kernel⟩
def j450 : Cert (M 1 12 3) := ⟨j449.1, by decide +kernel⟩
def j451 : Cert (M 2 12 3) := ⟨j450.1, by decide +kernel⟩
def j452 : Cert (M12 12 4) := ⟨j451.1, by decide +kernel⟩
def j453 : Cert (M12 12 5) := ⟨j452.1, by decide +kernel⟩
def j454 : Cert (M12 12 6) := ⟨j453.1, by decide +kernel⟩
def j455 : Cert (M12 12 7) := ⟨j454.1, by decide +kernel⟩
def j456 : Cert (M12 12 8) := ⟨j455.1, by decide +kernel⟩
def j457 : Cert (M12 12 9) := ⟨j456.1, by decide +kernel⟩
def j458 : Cert (M12 12 10) := ⟨j457.1, by decide +kernel⟩
def j459 : Cert (M12 12 11) := ⟨j458.1, by decide +kernel⟩
def j460 : Cert (M 1 12 12) := ⟨j459.1, by decide +kernel⟩
def j461 : Cert (M 2 12 12) := ⟨j460.1, by decide +kernel⟩
def j462 : Cert (M12 12 13) := ⟨j461.1, by decide +kernel⟩
def j463 : Cert (M12 12 14) := ⟨j462.1, by decide +kernel⟩
def j464 : Cert (M12 12 15) := ⟨j463.1, by decide +kernel⟩
def v1_12 : Cert (continuation 1 12) := ⟨j464.1, look1FullJoin (joinB 1 12 (lf j423.2) j424.2 (lf j426.2) (lf j427.2) j428.2 (lf j430.2) (lf j431.2) (lf j432.2) j433.2 (lf j435.2) j436.2 j438.2 j440.2 j442.2 (lf j444.2) (lf j445.2)) (joinM 1 12 j446.2 (lf j448.2) (lf j449.2) j450.2 (lf j452.2) (lf j453.2) (lf j454.2) (lf j455.2) (lf j456.2) (lf j457.2) (lf j458.2) (lf j459.2) j460.2 (lf j462.2) (lf j463.2) (lf j464.2))⟩
def v2_12 : Cert (continuation 2 12) := ⟨v1_12.1, look1FullJoin (joinB 2 12 (rf j423.2) j425.2 (rf j426.2) (rf j427.2) j429.2 (rf j430.2) (rf j431.2) (rf j432.2) j434.2 (rf j435.2) j437.2 j439.2 j441.2 j443.2 (rf j444.2) (rf j445.2)) (joinM 2 12 j447.2 (rf j448.2) (rf j449.2) j451.2 (rf j452.2) (rf j453.2) (rf j454.2) (rf j455.2) (rf j456.2) (rf j457.2) (rf j458.2) (rf j459.2) j461.2 (rf j462.2) (rf j463.2) (rf j464.2))⟩
def j465 : Cert (B12 13 0x1) := ⟨v2_12.1, by decide +kernel⟩
def j466 : Cert (B12 13 0x2) := ⟨j465.1, by decide +kernel⟩
def j467 : Cert (B12 13 0x4) := ⟨j466.1, by decide +kernel⟩
def j468 : Cert (B12 13 0x8) := ⟨j467.1, by decide +kernel⟩
def j469 : Cert (B12 13 0x200) := ⟨j468.1, by decide +kernel⟩
def j470 : Cert (B12 13 0x800) := ⟨j469.1, by decide +kernel⟩
def j471 : Cert (B12 13 0x1000) := ⟨j470.1, by decide +kernel⟩
def j472 : Cert (B12 13 0x2000) := ⟨j471.1, by decide +kernel⟩
def j473 : Cert (B12 13 0x20000) := ⟨j472.1, by decide +kernel⟩
def j474 : Cert (B12 13 0x40000) := ⟨j473.1, by decide +kernel⟩
def j475 : Cert (B12 13 0x80000) := ⟨j474.1, by decide +kernel⟩
def j476 : Cert (B12 13 0x1000000) := ⟨j475.1, by decide +kernel⟩
def j477 : Cert (B12 13 0x2000000) := ⟨j476.1, by decide +kernel⟩
def j478 : Cert (B12 13 0x4000000) := ⟨j477.1, by decide +kernel⟩
def j479 : Cert (B12 13 0x20000000) := ⟨j478.1, by decide +kernel⟩
def j480 : Cert (B12 13 0x1d8f1c5f0) := ⟨j479.1, by decide +kernel⟩
def j481 : Cert (M12 13 0) := ⟨j480.1, by decide +kernel⟩
def j482 : Cert (M12 13 1) := ⟨j481.1, by decide +kernel⟩
def j483 : Cert (M12 13 2) := ⟨j482.1, by decide +kernel⟩
def j484 : Cert (M12 13 3) := ⟨j483.1, by decide +kernel⟩
def j485 : Cert (M12 13 4) := ⟨j484.1, by decide +kernel⟩
def j486 : Cert (M12 13 5) := ⟨j485.1, by decide +kernel⟩
def j487 : Cert (M12 13 6) := ⟨j486.1, by decide +kernel⟩
def j488 : Cert (M12 13 7) := ⟨j487.1, by decide +kernel⟩
def j489 : Cert (M12 13 8) := ⟨j488.1, by decide +kernel⟩
def j490 : Cert (M12 13 9) := ⟨j489.1, by decide +kernel⟩
def j491 : Cert (M12 13 10) := ⟨j490.1, by decide +kernel⟩
def j492 : Cert (M12 13 11) := ⟨j491.1, by decide +kernel⟩
def j493 : Cert (M12 13 12) := ⟨j492.1, by decide +kernel⟩
def j494 : Cert (M 1 13 13) := ⟨j493.1, by decide +kernel⟩
def j495 : Cert (M 2 13 13) := ⟨j494.1, by decide +kernel⟩
def j496 : Cert (M12 13 14) := ⟨j495.1, by decide +kernel⟩
def j497 : Cert (M12 13 15) := ⟨j496.1, by decide +kernel⟩
def v1_13 : Cert (continuation 1 13) := ⟨j497.1, look1FullJoin (joinB 1 13 (lf j465.2) (lf j466.2) (lf j467.2) (lf j468.2) (lf j469.2) (lf j470.2) (lf j471.2) (lf j472.2) (lf j473.2) (lf j474.2) (lf j475.2) (lf j476.2) (lf j477.2) (lf j478.2) (lf j479.2) (lf j480.2)) (joinM 1 13 (lf j481.2) (lf j482.2) (lf j483.2) (lf j484.2) (lf j485.2) (lf j486.2) (lf j487.2) (lf j488.2) (lf j489.2) (lf j490.2) (lf j491.2) (lf j492.2) (lf j493.2) j494.2 (lf j496.2) (lf j497.2))⟩
def v2_13 : Cert (continuation 2 13) := ⟨v1_13.1, look1FullJoin (joinB 2 13 (rf j465.2) (rf j466.2) (rf j467.2) (rf j468.2) (rf j469.2) (rf j470.2) (rf j471.2) (rf j472.2) (rf j473.2) (rf j474.2) (rf j475.2) (rf j476.2) (rf j477.2) (rf j478.2) (rf j479.2) (rf j480.2)) (joinM 2 13 (rf j481.2) (rf j482.2) (rf j483.2) (rf j484.2) (rf j485.2) (rf j486.2) (rf j487.2) (rf j488.2) (rf j489.2) (rf j490.2) (rf j491.2) (rf j492.2) (rf j493.2) j495.2 (rf j496.2) (rf j497.2))⟩
def j498 : Cert (B12 14 0x1) := ⟨v2_13.1, by decide +kernel⟩
def j499 : Cert (B12 14 0x2) := ⟨j498.1, by decide +kernel⟩
def j500 : Cert (B12 14 0x4) := ⟨j499.1, by decide +kernel⟩
def j501 : Cert (B12 14 0x8) := ⟨j500.1, by decide +kernel⟩
def j502 : Cert (B12 14 0x200) := ⟨j501.1, by decide +kernel⟩
def j503 : Cert (B12 14 0x800) := ⟨j502.1, by decide +kernel⟩
def j504 : Cert (B12 14 0x1000) := ⟨j503.1, by decide +kernel⟩
def j505 : Cert (B12 14 0x2000) := ⟨j504.1, by decide +kernel⟩
def j506 : Cert (B12 14 0x20000) := ⟨j505.1, by decide +kernel⟩
def j507 : Cert (B12 14 0x40000) := ⟨j506.1, by decide +kernel⟩
def j508 : Cert (B12 14 0x80000) := ⟨j507.1, by decide +kernel⟩
def j509 : Cert (B 1 14 0x1000000) := ⟨j508.1, by decide +kernel⟩
def j510 : Cert (B 2 14 0x1000000) := ⟨j509.1, by decide +kernel⟩
def j511 : Cert (B12 14 0x2000000) := ⟨j510.1, by decide +kernel⟩
def j512 : Cert (B12 14 0x4000000) := ⟨j511.1, by decide +kernel⟩
def j513 : Cert (B12 14 0x20000000) := ⟨j512.1, by decide +kernel⟩
def j514 : Cert (B12 14 0x1d8f1c5f0) := ⟨j513.1, by decide +kernel⟩
def j515 : Cert (M12 14 0) := ⟨j514.1, by decide +kernel⟩
def j516 : Cert (M12 14 1) := ⟨j515.1, by decide +kernel⟩
def j517 : Cert (M12 14 2) := ⟨j516.1, by decide +kernel⟩
def j518 : Cert (M12 14 3) := ⟨j517.1, by decide +kernel⟩
def j519 : Cert (M12 14 4) := ⟨j518.1, by decide +kernel⟩
def j520 : Cert (M12 14 5) := ⟨j519.1, by decide +kernel⟩
def j521 : Cert (M12 14 6) := ⟨j520.1, by decide +kernel⟩
def j522 : Cert (M12 14 7) := ⟨j521.1, by decide +kernel⟩
def j523 : Cert (M12 14 8) := ⟨j522.1, by decide +kernel⟩
def j524 : Cert (M12 14 9) := ⟨j523.1, by decide +kernel⟩
def j525 : Cert (M12 14 10) := ⟨j524.1, by decide +kernel⟩
def j526 : Cert (M12 14 11) := ⟨j525.1, by decide +kernel⟩
def j527 : Cert (M12 14 12) := ⟨j526.1, by decide +kernel⟩
def j528 : Cert (M12 14 13) := ⟨j527.1, by decide +kernel⟩
def j529 : Cert (M12 14 14) := ⟨j528.1, by decide +kernel⟩
def j530 : Cert (M12 14 15) := ⟨j529.1, by decide +kernel⟩
def v1_14 : Cert (continuation 1 14) := ⟨j530.1, look1FullJoin (joinB 1 14 (lf j498.2) (lf j499.2) (lf j500.2) (lf j501.2) (lf j502.2) (lf j503.2) (lf j504.2) (lf j505.2) (lf j506.2) (lf j507.2) (lf j508.2) j509.2 (lf j511.2) (lf j512.2) (lf j513.2) (lf j514.2)) (joinM 1 14 (lf j515.2) (lf j516.2) (lf j517.2) (lf j518.2) (lf j519.2) (lf j520.2) (lf j521.2) (lf j522.2) (lf j523.2) (lf j524.2) (lf j525.2) (lf j526.2) (lf j527.2) (lf j528.2) (lf j529.2) (lf j530.2))⟩
def v2_14 : Cert (continuation 2 14) := ⟨v1_14.1, look1FullJoin (joinB 2 14 (rf j498.2) (rf j499.2) (rf j500.2) (rf j501.2) (rf j502.2) (rf j503.2) (rf j504.2) (rf j505.2) (rf j506.2) (rf j507.2) (rf j508.2) j510.2 (rf j511.2) (rf j512.2) (rf j513.2) (rf j514.2)) (joinM 2 14 (rf j515.2) (rf j516.2) (rf j517.2) (rf j518.2) (rf j519.2) (rf j520.2) (rf j521.2) (rf j522.2) (rf j523.2) (rf j524.2) (rf j525.2) (rf j526.2) (rf j527.2) (rf j528.2) (rf j529.2) (rf j530.2))⟩
def j531 : Cert (B12 15 0x1) := ⟨v2_14.1, by decide +kernel⟩
def j532 : Cert (B12 15 0x2) := ⟨j531.1, by decide +kernel⟩
def j533 : Cert (B12 15 0x4) := ⟨j532.1, by decide +kernel⟩
def j534 : Cert (B12 15 0x8) := ⟨j533.1, by decide +kernel⟩
def j535 : Cert (B12 15 0x200) := ⟨j534.1, by decide +kernel⟩
def j536 : Cert (B12 15 0x800) := ⟨j535.1, by decide +kernel⟩
def j537 : Cert (B12 15 0x1000) := ⟨j536.1, by decide +kernel⟩
def j538 : Cert (B12 15 0x2000) := ⟨j537.1, by decide +kernel⟩
def j539 : Cert (B12 15 0x20000) := ⟨j538.1, by decide +kernel⟩
def j540 : Cert (B12 15 0x40000) := ⟨j539.1, by decide +kernel⟩
def j541 : Cert (B12 15 0x80000) := ⟨j540.1, by decide +kernel⟩
def j542 : Cert (B12 15 0x1000000) := ⟨j541.1, by decide +kernel⟩
def j543 : Cert (B12 15 0x2000000) := ⟨j542.1, by decide +kernel⟩
def j544 : Cert (B12 15 0x4000000) := ⟨j543.1, by decide +kernel⟩
def j545 : Cert (B12 15 0x20000000) := ⟨j544.1, by decide +kernel⟩
def j546 : Cert (B12 15 0x1d8f1c5f0) := ⟨j545.1, by decide +kernel⟩
def j547 : Cert (M12 15 0) := ⟨j546.1, by decide +kernel⟩
def j548 : Cert (M12 15 1) := ⟨j547.1, by decide +kernel⟩
def j549 : Cert (M12 15 2) := ⟨j548.1, by decide +kernel⟩
def j550 : Cert (M12 15 3) := ⟨j549.1, by decide +kernel⟩
def j551 : Cert (M12 15 4) := ⟨j550.1, by decide +kernel⟩
def j552 : Cert (M12 15 5) := ⟨j551.1, by decide +kernel⟩
def j553 : Cert (M12 15 6) := ⟨j552.1, by decide +kernel⟩
def j554 : Cert (M12 15 7) := ⟨j553.1, by decide +kernel⟩
def j555 : Cert (M12 15 8) := ⟨j554.1, by decide +kernel⟩
def j556 : Cert (M12 15 9) := ⟨j555.1, by decide +kernel⟩
def j557 : Cert (M12 15 10) := ⟨j556.1, by decide +kernel⟩
def j558 : Cert (M12 15 11) := ⟨j557.1, by decide +kernel⟩
def j559 : Cert (M12 15 12) := ⟨j558.1, by decide +kernel⟩
def j560 : Cert (M12 15 13) := ⟨j559.1, by decide +kernel⟩
def j561 : Cert (M12 15 14) := ⟨j560.1, by decide +kernel⟩
def j562 : Cert (M12 15 15) := ⟨j561.1, by decide +kernel⟩
def v1_15 : Cert (continuation 1 15) := ⟨j562.1, look1FullJoin (joinB 1 15 (lf j531.2) (lf j532.2) (lf j533.2) (lf j534.2) (lf j535.2) (lf j536.2) (lf j537.2) (lf j538.2) (lf j539.2) (lf j540.2) (lf j541.2) (lf j542.2) (lf j543.2) (lf j544.2) (lf j545.2) (lf j546.2)) (joinM 1 15 (lf j547.2) (lf j548.2) (lf j549.2) (lf j550.2) (lf j551.2) (lf j552.2) (lf j553.2) (lf j554.2) (lf j555.2) (lf j556.2) (lf j557.2) (lf j558.2) (lf j559.2) (lf j560.2) (lf j561.2) (lf j562.2))⟩
def v2_15 : Cert (continuation 2 15) := ⟨v1_15.1, look1FullJoin (joinB 2 15 (rf j531.2) (rf j532.2) (rf j533.2) (rf j534.2) (rf j535.2) (rf j536.2) (rf j537.2) (rf j538.2) (rf j539.2) (rf j540.2) (rf j541.2) (rf j542.2) (rf j543.2) (rf j544.2) (rf j545.2) (rf j546.2)) (joinM 2 15 (rf j547.2) (rf j548.2) (rf j549.2) (rf j550.2) (rf j551.2) (rf j552.2) (rf j553.2) (rf j554.2) (rf j555.2) (rf j556.2) (rf j557.2) (rf j558.2) (rf j559.2) (rf j560.2) (rf j561.2) (rf j562.2))⟩
def j563 : Cert (B12 16 0x1) := ⟨v2_15.1, by decide +kernel⟩
def j564 : Cert (B12 16 0x2) := ⟨j563.1, by decide +kernel⟩
def j565 : Cert (B12 16 0x4) := ⟨j564.1, by decide +kernel⟩
def j566 : Cert (B 1 16 0x8) := ⟨j565.1, by decide +kernel⟩
def j567 : Cert (B 2 16 0x8) := ⟨j566.1, by decide +kernel⟩
def j568 : Cert (B12 16 0x200) := ⟨j567.1, by decide +kernel⟩
def j569 : Cert (B12 16 0x800) := ⟨j568.1, by decide +kernel⟩
def j570 : Cert (B 1 16 0x1000) := ⟨j569.1, by decide +kernel⟩
def j571 : Cert (B 2 16 0x1000) := ⟨j570.1, by decide +kernel⟩
def j572 : Cert (B12 16 0x2000) := ⟨j571.1, by decide +kernel⟩
def j573 : Cert (B12 16 0x20000) := ⟨j572.1, by decide +kernel⟩
def j574 : Cert (B12 16 0x40000) := ⟨j573.1, by decide +kernel⟩
def j575 : Cert (B12 16 0x80000) := ⟨j574.1, by decide +kernel⟩
def j576 : Cert (B12 16 0x1000000) := ⟨j575.1, by decide +kernel⟩
def j577 : Cert (B 1 16 0x2000000) := ⟨j576.1, by decide +kernel⟩
def j578 : Cert (B 2 16 0x2000000) := ⟨j577.1, by decide +kernel⟩
def j579 : Cert (B 1 16 0x4000000) := ⟨j578.1, by decide +kernel⟩
def j580 : Cert (B 2 16 0x4000000) := ⟨j579.1, by decide +kernel⟩
def j581 : Cert (B12 16 0x20000000) := ⟨j580.1, by decide +kernel⟩
def j582 : Cert (B12 16 0x1d8f1c5f0) := ⟨j581.1, by decide +kernel⟩
def j583 : Cert (M12 16 0) := ⟨j582.1, by decide +kernel⟩
def j584 : Cert (M 1 16 1) := ⟨j583.1, by decide +kernel⟩
def j585 : Cert (M 2 16 1) := ⟨j584.1, by decide +kernel⟩
def j586 : Cert (M12 16 2) := ⟨j585.1, by decide +kernel⟩
def j587 : Cert (M12 16 3) := ⟨j586.1, by decide +kernel⟩
def j588 : Cert (M12 16 4) := ⟨j587.1, by decide +kernel⟩
def j589 : Cert (M12 16 5) := ⟨j588.1, by decide +kernel⟩
def j590 : Cert (M12 16 6) := ⟨j589.1, by decide +kernel⟩
def j591 : Cert (M12 16 7) := ⟨j590.1, by decide +kernel⟩
def j592 : Cert (M12 16 8) := ⟨j591.1, by decide +kernel⟩
def j593 : Cert (M12 16 9) := ⟨j592.1, by decide +kernel⟩
def j594 : Cert (M12 16 10) := ⟨j593.1, by decide +kernel⟩
def j595 : Cert (M12 16 11) := ⟨j594.1, by decide +kernel⟩
def j596 : Cert (M12 16 12) := ⟨j595.1, by decide +kernel⟩
def j597 : Cert (M12 16 13) := ⟨j596.1, by decide +kernel⟩
def j598 : Cert (M12 16 14) := ⟨j597.1, by decide +kernel⟩
def j599 : Cert (M12 16 15) := ⟨j598.1, by decide +kernel⟩
def v1_16 : Cert (continuation 1 16) := ⟨j599.1, look1FullJoin (joinB 1 16 (lf j563.2) (lf j564.2) (lf j565.2) j566.2 (lf j568.2) (lf j569.2) j570.2 (lf j572.2) (lf j573.2) (lf j574.2) (lf j575.2) (lf j576.2) j577.2 j579.2 (lf j581.2) (lf j582.2)) (joinM 1 16 (lf j583.2) j584.2 (lf j586.2) (lf j587.2) (lf j588.2) (lf j589.2) (lf j590.2) (lf j591.2) (lf j592.2) (lf j593.2) (lf j594.2) (lf j595.2) (lf j596.2) (lf j597.2) (lf j598.2) (lf j599.2))⟩
def v2_16 : Cert (continuation 2 16) := ⟨v1_16.1, look1FullJoin (joinB 2 16 (rf j563.2) (rf j564.2) (rf j565.2) j567.2 (rf j568.2) (rf j569.2) j571.2 (rf j572.2) (rf j573.2) (rf j574.2) (rf j575.2) (rf j576.2) j578.2 j580.2 (rf j581.2) (rf j582.2)) (joinM 2 16 (rf j583.2) j585.2 (rf j586.2) (rf j587.2) (rf j588.2) (rf j589.2) (rf j590.2) (rf j591.2) (rf j592.2) (rf j593.2) (rf j594.2) (rf j595.2) (rf j596.2) (rf j597.2) (rf j598.2) (rf j599.2))⟩
def j600 : Cert (B12 17 0x1) := ⟨v2_16.1, by decide +kernel⟩
def j601 : Cert (B12 17 0x2) := ⟨j600.1, by decide +kernel⟩
def j602 : Cert (B12 17 0x4) := ⟨j601.1, by decide +kernel⟩
def j603 : Cert (B12 17 0x8) := ⟨j602.1, by decide +kernel⟩
def j604 : Cert (B12 17 0x200) := ⟨j603.1, by decide +kernel⟩
def j605 : Cert (B12 17 0x800) := ⟨j604.1, by decide +kernel⟩
def j606 : Cert (B12 17 0x1000) := ⟨j605.1, by decide +kernel⟩
def j607 : Cert (B12 17 0x2000) := ⟨j606.1, by decide +kernel⟩
def j608 : Cert (B12 17 0x20000) := ⟨j607.1, by decide +kernel⟩
def j609 : Cert (B12 17 0x40000) := ⟨j608.1, by decide +kernel⟩
def j610 : Cert (B12 17 0x80000) := ⟨j609.1, by decide +kernel⟩
def j611 : Cert (B12 17 0x1000000) := ⟨j610.1, by decide +kernel⟩
def j612 : Cert (B 1 17 0x2000000) := ⟨j611.1, by decide +kernel⟩
def j613 : Cert (B 2 17 0x2000000) := ⟨j612.1, by decide +kernel⟩
def j614 : Cert (B12 17 0x4000000) := ⟨j613.1, by decide +kernel⟩
def j615 : Cert (B12 17 0x20000000) := ⟨j614.1, by decide +kernel⟩
def j616 : Cert (B12 17 0x1d8f1c5f0) := ⟨j615.1, by decide +kernel⟩
def j617 : Cert (M12 17 0) := ⟨j616.1, by decide +kernel⟩
def j618 : Cert (M12 17 1) := ⟨j617.1, by decide +kernel⟩
def j619 : Cert (M12 17 2) := ⟨j618.1, by decide +kernel⟩
def j620 : Cert (M12 17 3) := ⟨j619.1, by decide +kernel⟩
def j621 : Cert (M12 17 4) := ⟨j620.1, by decide +kernel⟩
def j622 : Cert (M12 17 5) := ⟨j621.1, by decide +kernel⟩
def j623 : Cert (M12 17 6) := ⟨j622.1, by decide +kernel⟩
def j624 : Cert (M12 17 7) := ⟨j623.1, by decide +kernel⟩
def j625 : Cert (M12 17 8) := ⟨j624.1, by decide +kernel⟩
def j626 : Cert (M12 17 9) := ⟨j625.1, by decide +kernel⟩
def j627 : Cert (M12 17 10) := ⟨j626.1, by decide +kernel⟩
def j628 : Cert (M12 17 11) := ⟨j627.1, by decide +kernel⟩
def j629 : Cert (M12 17 12) := ⟨j628.1, by decide +kernel⟩
def j630 : Cert (M12 17 13) := ⟨j629.1, by decide +kernel⟩
def j631 : Cert (M12 17 14) := ⟨j630.1, by decide +kernel⟩
def j632 : Cert (M12 17 15) := ⟨j631.1, by decide +kernel⟩
def v1_17 : Cert (continuation 1 17) := ⟨j632.1, look1FullJoin (joinB 1 17 (lf j600.2) (lf j601.2) (lf j602.2) (lf j603.2) (lf j604.2) (lf j605.2) (lf j606.2) (lf j607.2) (lf j608.2) (lf j609.2) (lf j610.2) (lf j611.2) j612.2 (lf j614.2) (lf j615.2) (lf j616.2)) (joinM 1 17 (lf j617.2) (lf j618.2) (lf j619.2) (lf j620.2) (lf j621.2) (lf j622.2) (lf j623.2) (lf j624.2) (lf j625.2) (lf j626.2) (lf j627.2) (lf j628.2) (lf j629.2) (lf j630.2) (lf j631.2) (lf j632.2))⟩
def v2_17 : Cert (continuation 2 17) := ⟨v1_17.1, look1FullJoin (joinB 2 17 (rf j600.2) (rf j601.2) (rf j602.2) (rf j603.2) (rf j604.2) (rf j605.2) (rf j606.2) (rf j607.2) (rf j608.2) (rf j609.2) (rf j610.2) (rf j611.2) j613.2 (rf j614.2) (rf j615.2) (rf j616.2)) (joinM 2 17 (rf j617.2) (rf j618.2) (rf j619.2) (rf j620.2) (rf j621.2) (rf j622.2) (rf j623.2) (rf j624.2) (rf j625.2) (rf j626.2) (rf j627.2) (rf j628.2) (rf j629.2) (rf j630.2) (rf j631.2) (rf j632.2))⟩
def j633 : Cert (B12 18 0x1) := ⟨v2_17.1, by decide +kernel⟩
def j634 : Cert (B12 18 0x2) := ⟨j633.1, by decide +kernel⟩
def j635 : Cert (B12 18 0x4) := ⟨j634.1, by decide +kernel⟩
def j636 : Cert (B12 18 0x8) := ⟨j635.1, by decide +kernel⟩
def j637 : Cert (B12 18 0x200) := ⟨j636.1, by decide +kernel⟩
def j638 : Cert (B12 18 0x800) := ⟨j637.1, by decide +kernel⟩
def j639 : Cert (B12 18 0x1000) := ⟨j638.1, by decide +kernel⟩
def j640 : Cert (B12 18 0x2000) := ⟨j639.1, by decide +kernel⟩
def j641 : Cert (B12 18 0x20000) := ⟨j640.1, by decide +kernel⟩
def j642 : Cert (B12 18 0x40000) := ⟨j641.1, by decide +kernel⟩
def j643 : Cert (B12 18 0x80000) := ⟨j642.1, by decide +kernel⟩
def j644 : Cert (B12 18 0x1000000) := ⟨j643.1, by decide +kernel⟩
def j645 : Cert (B12 18 0x2000000) := ⟨j644.1, by decide +kernel⟩
def j646 : Cert (B12 18 0x4000000) := ⟨j645.1, by decide +kernel⟩
def j647 : Cert (B12 18 0x20000000) := ⟨j646.1, by decide +kernel⟩
def j648 : Cert (B12 18 0x1d8f1c5f0) := ⟨j647.1, by decide +kernel⟩
def j649 : Cert (M12 18 0) := ⟨j648.1, by decide +kernel⟩
def j650 : Cert (M12 18 1) := ⟨j649.1, by decide +kernel⟩
def j651 : Cert (M12 18 2) := ⟨j650.1, by decide +kernel⟩
def j652 : Cert (M12 18 3) := ⟨j651.1, by decide +kernel⟩
def j653 : Cert (M12 18 4) := ⟨j652.1, by decide +kernel⟩
def j654 : Cert (M12 18 5) := ⟨j653.1, by decide +kernel⟩
def j655 : Cert (M12 18 6) := ⟨j654.1, by decide +kernel⟩
def j656 : Cert (M12 18 7) := ⟨j655.1, by decide +kernel⟩
def j657 : Cert (M12 18 8) := ⟨j656.1, by decide +kernel⟩
def j658 : Cert (M12 18 9) := ⟨j657.1, by decide +kernel⟩
def j659 : Cert (M12 18 10) := ⟨j658.1, by decide +kernel⟩
def j660 : Cert (M12 18 11) := ⟨j659.1, by decide +kernel⟩
def j661 : Cert (M12 18 12) := ⟨j660.1, by decide +kernel⟩
def j662 : Cert (M12 18 13) := ⟨j661.1, by decide +kernel⟩
def j663 : Cert (M12 18 14) := ⟨j662.1, by decide +kernel⟩
def j664 : Cert (M12 18 15) := ⟨j663.1, by decide +kernel⟩
def v1_18 : Cert (continuation 1 18) := ⟨j664.1, look1FullJoin (joinB 1 18 (lf j633.2) (lf j634.2) (lf j635.2) (lf j636.2) (lf j637.2) (lf j638.2) (lf j639.2) (lf j640.2) (lf j641.2) (lf j642.2) (lf j643.2) (lf j644.2) (lf j645.2) (lf j646.2) (lf j647.2) (lf j648.2)) (joinM 1 18 (lf j649.2) (lf j650.2) (lf j651.2) (lf j652.2) (lf j653.2) (lf j654.2) (lf j655.2) (lf j656.2) (lf j657.2) (lf j658.2) (lf j659.2) (lf j660.2) (lf j661.2) (lf j662.2) (lf j663.2) (lf j664.2))⟩
def v2_18 : Cert (continuation 2 18) := ⟨v1_18.1, look1FullJoin (joinB 2 18 (rf j633.2) (rf j634.2) (rf j635.2) (rf j636.2) (rf j637.2) (rf j638.2) (rf j639.2) (rf j640.2) (rf j641.2) (rf j642.2) (rf j643.2) (rf j644.2) (rf j645.2) (rf j646.2) (rf j647.2) (rf j648.2)) (joinM 2 18 (rf j649.2) (rf j650.2) (rf j651.2) (rf j652.2) (rf j653.2) (rf j654.2) (rf j655.2) (rf j656.2) (rf j657.2) (rf j658.2) (rf j659.2) (rf j660.2) (rf j661.2) (rf j662.2) (rf j663.2) (rf j664.2))⟩
def j665 : Cert (B12 19 0x1) := ⟨v2_18.1, by decide +kernel⟩
def j666 : Cert (B12 19 0x2) := ⟨j665.1, by decide +kernel⟩
def j667 : Cert (B12 19 0x4) := ⟨j666.1, by decide +kernel⟩
def j668 : Cert (B12 19 0x8) := ⟨j667.1, by decide +kernel⟩
def j669 : Cert (B12 19 0x200) := ⟨j668.1, by decide +kernel⟩
def j670 : Cert (B12 19 0x800) := ⟨j669.1, by decide +kernel⟩
def j671 : Cert (B12 19 0x1000) := ⟨j670.1, by decide +kernel⟩
def j672 : Cert (B12 19 0x2000) := ⟨j671.1, by decide +kernel⟩
def j673 : Cert (B12 19 0x20000) := ⟨j672.1, by decide +kernel⟩
def j674 : Cert (B12 19 0x40000) := ⟨j673.1, by decide +kernel⟩
def j675 : Cert (B12 19 0x80000) := ⟨j674.1, by decide +kernel⟩
def j676 : Cert (B 1 19 0x1000000) := ⟨j675.1, by decide +kernel⟩
def j677 : Cert (B 2 19 0x1000000) := ⟨j676.1, by decide +kernel⟩
def j678 : Cert (B12 19 0x2000000) := ⟨j677.1, by decide +kernel⟩
def j679 : Cert (B12 19 0x4000000) := ⟨j678.1, by decide +kernel⟩
def j680 : Cert (B12 19 0x20000000) := ⟨j679.1, by decide +kernel⟩
def j681 : Cert (B12 19 0x1d8f1c5f0) := ⟨j680.1, by decide +kernel⟩
def j682 : Cert (M12 19 0) := ⟨j681.1, by decide +kernel⟩
def j683 : Cert (M12 19 1) := ⟨j682.1, by decide +kernel⟩
def j684 : Cert (M12 19 2) := ⟨j683.1, by decide +kernel⟩
def j685 : Cert (M12 19 3) := ⟨j684.1, by decide +kernel⟩
def j686 : Cert (M12 19 4) := ⟨j685.1, by decide +kernel⟩
def j687 : Cert (M12 19 5) := ⟨j686.1, by decide +kernel⟩
def j688 : Cert (M12 19 6) := ⟨j687.1, by decide +kernel⟩
def j689 : Cert (M12 19 7) := ⟨j688.1, by decide +kernel⟩
def j690 : Cert (M12 19 8) := ⟨j689.1, by decide +kernel⟩
def j691 : Cert (M12 19 9) := ⟨j690.1, by decide +kernel⟩
def j692 : Cert (M12 19 10) := ⟨j691.1, by decide +kernel⟩
def j693 : Cert (M12 19 11) := ⟨j692.1, by decide +kernel⟩
def j694 : Cert (M12 19 12) := ⟨j693.1, by decide +kernel⟩
def j695 : Cert (M12 19 13) := ⟨j694.1, by decide +kernel⟩
def j696 : Cert (M 1 19 14) := ⟨j695.1, by decide +kernel⟩
def j697 : Cert (M 2 19 14) := ⟨j696.1, by decide +kernel⟩
def j698 : Cert (M12 19 15) := ⟨j697.1, by decide +kernel⟩
def v1_19 : Cert (continuation 1 19) := ⟨j698.1, look1FullJoin (joinB 1 19 (lf j665.2) (lf j666.2) (lf j667.2) (lf j668.2) (lf j669.2) (lf j670.2) (lf j671.2) (lf j672.2) (lf j673.2) (lf j674.2) (lf j675.2) j676.2 (lf j678.2) (lf j679.2) (lf j680.2) (lf j681.2)) (joinM 1 19 (lf j682.2) (lf j683.2) (lf j684.2) (lf j685.2) (lf j686.2) (lf j687.2) (lf j688.2) (lf j689.2) (lf j690.2) (lf j691.2) (lf j692.2) (lf j693.2) (lf j694.2) (lf j695.2) j696.2 (lf j698.2))⟩
def v2_19 : Cert (continuation 2 19) := ⟨v1_19.1, look1FullJoin (joinB 2 19 (rf j665.2) (rf j666.2) (rf j667.2) (rf j668.2) (rf j669.2) (rf j670.2) (rf j671.2) (rf j672.2) (rf j673.2) (rf j674.2) (rf j675.2) j677.2 (rf j678.2) (rf j679.2) (rf j680.2) (rf j681.2)) (joinM 2 19 (rf j682.2) (rf j683.2) (rf j684.2) (rf j685.2) (rf j686.2) (rf j687.2) (rf j688.2) (rf j689.2) (rf j690.2) (rf j691.2) (rf j692.2) (rf j693.2) (rf j694.2) (rf j695.2) j697.2 (rf j698.2))⟩
def j699 : Cert (B12 20 0x1) := ⟨v2_19.1, by decide +kernel⟩
def j700 : Cert (B12 20 0x2) := ⟨j699.1, by decide +kernel⟩
def j701 : Cert (B12 20 0x4) := ⟨j700.1, by decide +kernel⟩
def j702 : Cert (B12 20 0x8) := ⟨j701.1, by decide +kernel⟩
def j703 : Cert (B12 20 0x200) := ⟨j702.1, by decide +kernel⟩
def j704 : Cert (B12 20 0x800) := ⟨j703.1, by decide +kernel⟩
def j705 : Cert (B12 20 0x1000) := ⟨j704.1, by decide +kernel⟩
def j706 : Cert (B12 20 0x2000) := ⟨j705.1, by decide +kernel⟩
def j707 : Cert (B12 20 0x20000) := ⟨j706.1, by decide +kernel⟩
def j708 : Cert (B12 20 0x40000) := ⟨j707.1, by decide +kernel⟩
def j709 : Cert (B12 20 0x80000) := ⟨j708.1, by decide +kernel⟩
def j710 : Cert (B 1 20 0x1000000) := ⟨j709.1, by decide +kernel⟩
def j711 : Cert (B 2 20 0x1000000) := ⟨j710.1, by decide +kernel⟩
def j712 : Cert (B 1 20 0x2000000) := ⟨j711.1, by decide +kernel⟩
def j713 : Cert (B 2 20 0x2000000) := ⟨j712.1, by decide +kernel⟩
def j714 : Cert (B12 20 0x4000000) := ⟨j713.1, by decide +kernel⟩
def j715 : Cert (B12 20 0x20000000) := ⟨j714.1, by decide +kernel⟩
def j716 : Cert (B12 20 0x1d8f1c5f0) := ⟨j715.1, by decide +kernel⟩
def j717 : Cert (M12 20 0) := ⟨j716.1, by decide +kernel⟩
def j718 : Cert (M 1 20 1) := ⟨j717.1, by decide +kernel⟩
def j719 : Cert (M 2 20 1) := ⟨j718.1, by decide +kernel⟩
def j720 : Cert (M12 20 2) := ⟨j719.1, by decide +kernel⟩
def j721 : Cert (M12 20 3) := ⟨j720.1, by decide +kernel⟩
def j722 : Cert (M12 20 4) := ⟨j721.1, by decide +kernel⟩
def j723 : Cert (M12 20 5) := ⟨j722.1, by decide +kernel⟩
def j724 : Cert (M12 20 6) := ⟨j723.1, by decide +kernel⟩
def j725 : Cert (M12 20 7) := ⟨j724.1, by decide +kernel⟩
def j726 : Cert (M12 20 8) := ⟨j725.1, by decide +kernel⟩
def j727 : Cert (M12 20 9) := ⟨j726.1, by decide +kernel⟩
def j728 : Cert (M12 20 10) := ⟨j727.1, by decide +kernel⟩
def j729 : Cert (M12 20 11) := ⟨j728.1, by decide +kernel⟩
def j730 : Cert (M12 20 12) := ⟨j729.1, by decide +kernel⟩
def j731 : Cert (M12 20 13) := ⟨j730.1, by decide +kernel⟩
def j732 : Cert (M12 20 14) := ⟨j731.1, by decide +kernel⟩
def j733 : Cert (M12 20 15) := ⟨j732.1, by decide +kernel⟩
def v1_20 : Cert (continuation 1 20) := ⟨j733.1, look1FullJoin (joinB 1 20 (lf j699.2) (lf j700.2) (lf j701.2) (lf j702.2) (lf j703.2) (lf j704.2) (lf j705.2) (lf j706.2) (lf j707.2) (lf j708.2) (lf j709.2) j710.2 j712.2 (lf j714.2) (lf j715.2) (lf j716.2)) (joinM 1 20 (lf j717.2) j718.2 (lf j720.2) (lf j721.2) (lf j722.2) (lf j723.2) (lf j724.2) (lf j725.2) (lf j726.2) (lf j727.2) (lf j728.2) (lf j729.2) (lf j730.2) (lf j731.2) (lf j732.2) (lf j733.2))⟩
def v2_20 : Cert (continuation 2 20) := ⟨v1_20.1, look1FullJoin (joinB 2 20 (rf j699.2) (rf j700.2) (rf j701.2) (rf j702.2) (rf j703.2) (rf j704.2) (rf j705.2) (rf j706.2) (rf j707.2) (rf j708.2) (rf j709.2) j711.2 j713.2 (rf j714.2) (rf j715.2) (rf j716.2)) (joinM 2 20 (rf j717.2) j719.2 (rf j720.2) (rf j721.2) (rf j722.2) (rf j723.2) (rf j724.2) (rf j725.2) (rf j726.2) (rf j727.2) (rf j728.2) (rf j729.2) (rf j730.2) (rf j731.2) (rf j732.2) (rf j733.2))⟩
def j734 : Cert (B12 21 0x1) := ⟨v2_20.1, by decide +kernel⟩
def j735 : Cert (B12 21 0x2) := ⟨j734.1, by decide +kernel⟩
def j736 : Cert (B12 21 0x4) := ⟨j735.1, by decide +kernel⟩
def j737 : Cert (B12 21 0x8) := ⟨j736.1, by decide +kernel⟩
def j738 : Cert (B12 21 0x200) := ⟨j737.1, by decide +kernel⟩
def j739 : Cert (B12 21 0x800) := ⟨j738.1, by decide +kernel⟩
def j740 : Cert (B12 21 0x1000) := ⟨j739.1, by decide +kernel⟩
def j741 : Cert (B12 21 0x2000) := ⟨j740.1, by decide +kernel⟩
def j742 : Cert (B12 21 0x20000) := ⟨j741.1, by decide +kernel⟩
def j743 : Cert (B12 21 0x40000) := ⟨j742.1, by decide +kernel⟩
def j744 : Cert (B12 21 0x80000) := ⟨j743.1, by decide +kernel⟩
def j745 : Cert (B12 21 0x1000000) := ⟨j744.1, by decide +kernel⟩
def j746 : Cert (B12 21 0x2000000) := ⟨j745.1, by decide +kernel⟩
def j747 : Cert (B12 21 0x4000000) := ⟨j746.1, by decide +kernel⟩
def j748 : Cert (B12 21 0x20000000) := ⟨j747.1, by decide +kernel⟩
def j749 : Cert (B12 21 0x1d8f1c5f0) := ⟨j748.1, by decide +kernel⟩
def j750 : Cert (M12 21 0) := ⟨j749.1, by decide +kernel⟩
def j751 : Cert (M12 21 1) := ⟨j750.1, by decide +kernel⟩
def j752 : Cert (M12 21 2) := ⟨j751.1, by decide +kernel⟩
def j753 : Cert (M12 21 3) := ⟨j752.1, by decide +kernel⟩
def j754 : Cert (M12 21 4) := ⟨j753.1, by decide +kernel⟩
def j755 : Cert (M12 21 5) := ⟨j754.1, by decide +kernel⟩
def j756 : Cert (M12 21 6) := ⟨j755.1, by decide +kernel⟩
def j757 : Cert (M12 21 7) := ⟨j756.1, by decide +kernel⟩
def j758 : Cert (M12 21 8) := ⟨j757.1, by decide +kernel⟩
def j759 : Cert (M12 21 9) := ⟨j758.1, by decide +kernel⟩
def j760 : Cert (M12 21 10) := ⟨j759.1, by decide +kernel⟩
def j761 : Cert (M12 21 11) := ⟨j760.1, by decide +kernel⟩
def j762 : Cert (M12 21 12) := ⟨j761.1, by decide +kernel⟩
def j763 : Cert (M12 21 13) := ⟨j762.1, by decide +kernel⟩
def j764 : Cert (M12 21 14) := ⟨j763.1, by decide +kernel⟩
def j765 : Cert (M12 21 15) := ⟨j764.1, by decide +kernel⟩
def v1_21 : Cert (continuation 1 21) := ⟨j765.1, look1FullJoin (joinB 1 21 (lf j734.2) (lf j735.2) (lf j736.2) (lf j737.2) (lf j738.2) (lf j739.2) (lf j740.2) (lf j741.2) (lf j742.2) (lf j743.2) (lf j744.2) (lf j745.2) (lf j746.2) (lf j747.2) (lf j748.2) (lf j749.2)) (joinM 1 21 (lf j750.2) (lf j751.2) (lf j752.2) (lf j753.2) (lf j754.2) (lf j755.2) (lf j756.2) (lf j757.2) (lf j758.2) (lf j759.2) (lf j760.2) (lf j761.2) (lf j762.2) (lf j763.2) (lf j764.2) (lf j765.2))⟩
def v2_21 : Cert (continuation 2 21) := ⟨v1_21.1, look1FullJoin (joinB 2 21 (rf j734.2) (rf j735.2) (rf j736.2) (rf j737.2) (rf j738.2) (rf j739.2) (rf j740.2) (rf j741.2) (rf j742.2) (rf j743.2) (rf j744.2) (rf j745.2) (rf j746.2) (rf j747.2) (rf j748.2) (rf j749.2)) (joinM 2 21 (rf j750.2) (rf j751.2) (rf j752.2) (rf j753.2) (rf j754.2) (rf j755.2) (rf j756.2) (rf j757.2) (rf j758.2) (rf j759.2) (rf j760.2) (rf j761.2) (rf j762.2) (rf j763.2) (rf j764.2) (rf j765.2))⟩
def j766 : Cert (B12 22 0x1) := ⟨v2_21.1, by decide +kernel⟩
def j767 : Cert (B12 22 0x2) := ⟨j766.1, by decide +kernel⟩
def j768 : Cert (B 1 22 0x4) := ⟨j767.1, by decide +kernel⟩
def j769 : Cert (B 2 22 0x4) := ⟨j768.1, by decide +kernel⟩
def j770 : Cert (B 1 22 0x8) := ⟨j769.1, by decide +kernel⟩
def j771 : Cert (B 2 22 0x8) := ⟨j770.1, by decide +kernel⟩
def j772 : Cert (B12 22 0x200) := ⟨j771.1, by decide +kernel⟩
def j773 : Cert (B12 22 0x800) := ⟨j772.1, by decide +kernel⟩
def j774 : Cert (B 1 22 0x1000) := ⟨j773.1, by decide +kernel⟩
def j775 : Cert (B 2 22 0x1000) := ⟨j774.1, by decide +kernel⟩
def j776 : Cert (B 1 22 0x2000) := ⟨j775.1, by decide +kernel⟩
def j777 : Cert (B 2 22 0x2000) := ⟨j776.1, by decide +kernel⟩
def j778 : Cert (B12 22 0x20000) := ⟨j777.1, by decide +kernel⟩
def j779 : Cert (B12 22 0x40000) := ⟨j778.1, by decide +kernel⟩
def j780 : Cert (B12 22 0x80000) := ⟨j779.1, by decide +kernel⟩
def j781 : Cert (B12 22 0x1000000) := ⟨j780.1, by decide +kernel⟩
def j782 : Cert (B12 22 0x2000000) := ⟨j781.1, by decide +kernel⟩
def j783 : Cert (B12 22 0x4000000) := ⟨j782.1, by decide +kernel⟩
def j784 : Cert (B12 22 0x20000000) := ⟨j783.1, by decide +kernel⟩
def j785 : Cert (B12 22 0x1d8f1c5f0) := ⟨j784.1, by decide +kernel⟩
def j786 : Cert (M12 22 0) := ⟨j785.1, by decide +kernel⟩
def j787 : Cert (M12 22 1) := ⟨j786.1, by decide +kernel⟩
def j788 : Cert (M12 22 2) := ⟨j787.1, by decide +kernel⟩
def j789 : Cert (M12 22 3) := ⟨j788.1, by decide +kernel⟩
def j790 : Cert (M12 22 4) := ⟨j789.1, by decide +kernel⟩
def j791 : Cert (M 1 22 5) := ⟨j790.1, by decide +kernel⟩
def j792 : Cert (M 2 22 5) := ⟨j791.1, by decide +kernel⟩
def j793 : Cert (M12 22 6) := ⟨j792.1, by decide +kernel⟩
def j794 : Cert (M12 22 7) := ⟨j793.1, by decide +kernel⟩
def j795 : Cert (M 1 22 8) := ⟨j794.1, by decide +kernel⟩
def j796 : Cert (M 2 22 8) := ⟨j795.1, by decide +kernel⟩
def j797 : Cert (M12 22 9) := ⟨j796.1, by decide +kernel⟩
def j798 : Cert (M12 22 10) := ⟨j797.1, by decide +kernel⟩
def j799 : Cert (M12 22 11) := ⟨j798.1, by decide +kernel⟩
def j800 : Cert (M 1 22 12) := ⟨j799.1, by decide +kernel⟩
def j801 : Cert (M 2 22 12) := ⟨j800.1, by decide +kernel⟩
def j802 : Cert (M12 22 13) := ⟨j801.1, by decide +kernel⟩
def j803 : Cert (M12 22 14) := ⟨j802.1, by decide +kernel⟩
def j804 : Cert (M12 22 15) := ⟨j803.1, by decide +kernel⟩
def v1_22 : Cert (continuation 1 22) := ⟨j804.1, look1FullJoin (joinB 1 22 (lf j766.2) (lf j767.2) j768.2 j770.2 (lf j772.2) (lf j773.2) j774.2 j776.2 (lf j778.2) (lf j779.2) (lf j780.2) (lf j781.2) (lf j782.2) (lf j783.2) (lf j784.2) (lf j785.2)) (joinM 1 22 (lf j786.2) (lf j787.2) (lf j788.2) (lf j789.2) (lf j790.2) j791.2 (lf j793.2) (lf j794.2) j795.2 (lf j797.2) (lf j798.2) (lf j799.2) j800.2 (lf j802.2) (lf j803.2) (lf j804.2))⟩
def v2_22 : Cert (continuation 2 22) := ⟨v1_22.1, look1FullJoin (joinB 2 22 (rf j766.2) (rf j767.2) j769.2 j771.2 (rf j772.2) (rf j773.2) j775.2 j777.2 (rf j778.2) (rf j779.2) (rf j780.2) (rf j781.2) (rf j782.2) (rf j783.2) (rf j784.2) (rf j785.2)) (joinM 2 22 (rf j786.2) (rf j787.2) (rf j788.2) (rf j789.2) (rf j790.2) j792.2 (rf j793.2) (rf j794.2) j796.2 (rf j797.2) (rf j798.2) (rf j799.2) j801.2 (rf j802.2) (rf j803.2) (rf j804.2))⟩
def j805 : Cert (B12 23 0x1) := ⟨v2_22.1, by decide +kernel⟩
def j806 : Cert (B12 23 0x2) := ⟨j805.1, by decide +kernel⟩
def j807 : Cert (B12 23 0x4) := ⟨j806.1, by decide +kernel⟩
def j808 : Cert (B12 23 0x8) := ⟨j807.1, by decide +kernel⟩
def j809 : Cert (B12 23 0x200) := ⟨j808.1, by decide +kernel⟩
def j810 : Cert (B12 23 0x800) := ⟨j809.1, by decide +kernel⟩
def j811 : Cert (B 1 23 0x1000) := ⟨j810.1, by decide +kernel⟩
def j812 : Cert (B 2 23 0x1000) := ⟨j811.1, by decide +kernel⟩
def j813 : Cert (B12 23 0x2000) := ⟨j812.1, by decide +kernel⟩
def j814 : Cert (B12 23 0x20000) := ⟨j813.1, by decide +kernel⟩
def j815 : Cert (B12 23 0x40000) := ⟨j814.1, by decide +kernel⟩
def j816 : Cert (B12 23 0x80000) := ⟨j815.1, by decide +kernel⟩
def j817 : Cert (B 1 23 0x1000000) := ⟨j816.1, by decide +kernel⟩
def j818 : Cert (B 2 23 0x1000000) := ⟨j817.1, by decide +kernel⟩
def j819 : Cert (B12 23 0x2000000) := ⟨j818.1, by decide +kernel⟩
def j820 : Cert (B12 23 0x4000000) := ⟨j819.1, by decide +kernel⟩
def j821 : Cert (B12 23 0x20000000) := ⟨j820.1, by decide +kernel⟩
def j822 : Cert (B12 23 0x1d8f1c5f0) := ⟨j821.1, by decide +kernel⟩
def j823 : Cert (M12 23 0) := ⟨j822.1, by decide +kernel⟩
def j824 : Cert (M12 23 1) := ⟨j823.1, by decide +kernel⟩
def j825 : Cert (M12 23 2) := ⟨j824.1, by decide +kernel⟩
def j826 : Cert (M12 23 3) := ⟨j825.1, by decide +kernel⟩
def j827 : Cert (M12 23 4) := ⟨j826.1, by decide +kernel⟩
def j828 : Cert (M12 23 5) := ⟨j827.1, by decide +kernel⟩
def j829 : Cert (M12 23 6) := ⟨j828.1, by decide +kernel⟩
def j830 : Cert (M12 23 7) := ⟨j829.1, by decide +kernel⟩
def j831 : Cert (M12 23 8) := ⟨j830.1, by decide +kernel⟩
def j832 : Cert (M 1 23 9) := ⟨j831.1, by decide +kernel⟩
def j833 : Cert (M 2 23 9) := ⟨j832.1, by decide +kernel⟩
def j834 : Cert (M12 23 10) := ⟨j833.1, by decide +kernel⟩
def j835 : Cert (M12 23 11) := ⟨j834.1, by decide +kernel⟩
def j836 : Cert (M12 23 12) := ⟨j835.1, by decide +kernel⟩
def j837 : Cert (M12 23 13) := ⟨j836.1, by decide +kernel⟩
def j838 : Cert (M12 23 14) := ⟨j837.1, by decide +kernel⟩
def j839 : Cert (M12 23 15) := ⟨j838.1, by decide +kernel⟩
def v1_23 : Cert (continuation 1 23) := ⟨j839.1, look1FullJoin (joinB 1 23 (lf j805.2) (lf j806.2) (lf j807.2) (lf j808.2) (lf j809.2) (lf j810.2) j811.2 (lf j813.2) (lf j814.2) (lf j815.2) (lf j816.2) j817.2 (lf j819.2) (lf j820.2) (lf j821.2) (lf j822.2)) (joinM 1 23 (lf j823.2) (lf j824.2) (lf j825.2) (lf j826.2) (lf j827.2) (lf j828.2) (lf j829.2) (lf j830.2) (lf j831.2) j832.2 (lf j834.2) (lf j835.2) (lf j836.2) (lf j837.2) (lf j838.2) (lf j839.2))⟩
def v2_23 : Cert (continuation 2 23) := ⟨v1_23.1, look1FullJoin (joinB 2 23 (rf j805.2) (rf j806.2) (rf j807.2) (rf j808.2) (rf j809.2) (rf j810.2) j812.2 (rf j813.2) (rf j814.2) (rf j815.2) (rf j816.2) j818.2 (rf j819.2) (rf j820.2) (rf j821.2) (rf j822.2)) (joinM 2 23 (rf j823.2) (rf j824.2) (rf j825.2) (rf j826.2) (rf j827.2) (rf j828.2) (rf j829.2) (rf j830.2) (rf j831.2) j833.2 (rf j834.2) (rf j835.2) (rf j836.2) (rf j837.2) (rf j838.2) (rf j839.2))⟩
def j840 : Cert (B12 24 0x1) := ⟨v2_23.1, by decide +kernel⟩
def j841 : Cert (B 1 24 0x2) := ⟨j840.1, by decide +kernel⟩
def j842 : Cert (B 2 24 0x2) := ⟨j841.1, by decide +kernel⟩
def j843 : Cert (B12 24 0x4) := ⟨j842.1, by decide +kernel⟩
def j844 : Cert (B 1 24 0x8) := ⟨j843.1, by decide +kernel⟩
def j845 : Cert (B 2 24 0x8) := ⟨j844.1, by decide +kernel⟩
def j846 : Cert (B 1 24 0x200) := ⟨j845.1, by decide +kernel⟩
def j847 : Cert (B 2 24 0x200) := ⟨j846.1, by decide +kernel⟩
def j848 : Cert (B 1 24 0x800) := ⟨j847.1, by decide +kernel⟩
def j849 : Cert (B 2 24 0x800) := ⟨j848.1, by decide +kernel⟩
def j850 : Cert (B 1 24 0x1000) := ⟨j849.1, by decide +kernel⟩
def j851 : Cert (B 2 24 0x1000) := ⟨j850.1, by decide +kernel⟩
def j852 : Cert (B12 24 0x2000) := ⟨j851.1, by decide +kernel⟩
def j853 : Cert (B 1 24 0x20000) := ⟨j852.1, by decide +kernel⟩
def j854 : Cert (B 2 24 0x20000) := ⟨j853.1, by decide +kernel⟩
def j855 : Cert (B12 24 0x40000) := ⟨j854.1, by decide +kernel⟩
def j856 : Cert (B 1 24 0x80000) := ⟨j855.1, by decide +kernel⟩
def j857 : Cert (B 2 24 0x80000) := ⟨j856.1, by decide +kernel⟩
def j858 : Cert (B 1 24 0x1000000) := ⟨j857.1, by decide +kernel⟩
def j859 : Cert (B 2 24 0x1000000) := ⟨j858.1, by decide +kernel⟩
def j860 : Cert (B12 24 0x2000000) := ⟨j859.1, by decide +kernel⟩
def j861 : Cert (B12 24 0x4000000) := ⟨j860.1, by decide +kernel⟩
def j862 : Cert (B 1 24 0x20000000) := ⟨j861.1, by decide +kernel⟩
def j863 : Cert (B 2 24 0x20000000) := ⟨j862.1, by decide +kernel⟩
def j864 : Cert (B12 24 0x1d8f1c5f0) := ⟨j863.1, by decide +kernel⟩
def j865 : Cert (M12 24 0) := ⟨j864.1, by decide +kernel⟩
def j866 : Cert (M12 24 1) := ⟨j865.1, by decide +kernel⟩
def j867 : Cert (M12 24 2) := ⟨j866.1, by decide +kernel⟩
def j868 : Cert (M12 24 3) := ⟨j867.1, by decide +kernel⟩
def j869 : Cert (M12 24 4) := ⟨j868.1, by decide +kernel⟩
def j870 : Cert (M12 24 5) := ⟨j869.1, by decide +kernel⟩
def j871 : Cert (M 1 24 6) := ⟨j870.1, by decide +kernel⟩
def j872 : Cert (M 2 24 6) := ⟨j871.1, by decide +kernel⟩
def j873 : Cert (M12 24 7) := ⟨j872.1, by decide +kernel⟩
def j874 : Cert (M12 24 8) := ⟨j873.1, by decide +kernel⟩
def j875 : Cert (M 1 24 9) := ⟨j874.1, by decide +kernel⟩
def j876 : Cert (M 2 24 9) := ⟨j875.1, by decide +kernel⟩
def j877 : Cert (M12 24 10) := ⟨j876.1, by decide +kernel⟩
def j878 : Cert (M 1 24 11) := ⟨j877.1, by decide +kernel⟩
def j879 : Cert (M 2 24 11) := ⟨j878.1, by decide +kernel⟩
def j880 : Cert (M12 24 12) := ⟨j879.1, by decide +kernel⟩
def j881 : Cert (M12 24 13) := ⟨j880.1, by decide +kernel⟩
def j882 : Cert (M12 24 14) := ⟨j881.1, by decide +kernel⟩
def j883 : Cert (M12 24 15) := ⟨j882.1, by decide +kernel⟩
def v1_24 : Cert (continuation 1 24) := ⟨j883.1, look1FullJoin (joinB 1 24 (lf j840.2) j841.2 (lf j843.2) j844.2 j846.2 j848.2 j850.2 (lf j852.2) j853.2 (lf j855.2) j856.2 j858.2 (lf j860.2) (lf j861.2) j862.2 (lf j864.2)) (joinM 1 24 (lf j865.2) (lf j866.2) (lf j867.2) (lf j868.2) (lf j869.2) (lf j870.2) j871.2 (lf j873.2) (lf j874.2) j875.2 (lf j877.2) j878.2 (lf j880.2) (lf j881.2) (lf j882.2) (lf j883.2))⟩
def v2_24 : Cert (continuation 2 24) := ⟨v1_24.1, look1FullJoin (joinB 2 24 (rf j840.2) j842.2 (rf j843.2) j845.2 j847.2 j849.2 j851.2 (rf j852.2) j854.2 (rf j855.2) j857.2 j859.2 (rf j860.2) (rf j861.2) j863.2 (rf j864.2)) (joinM 2 24 (rf j865.2) (rf j866.2) (rf j867.2) (rf j868.2) (rf j869.2) (rf j870.2) j872.2 (rf j873.2) (rf j874.2) j876.2 (rf j877.2) j879.2 (rf j880.2) (rf j881.2) (rf j882.2) (rf j883.2))⟩
def j884 : Cert (B12 25 0x1) := ⟨v2_24.1, by decide +kernel⟩
def j885 : Cert (B12 25 0x2) := ⟨j884.1, by decide +kernel⟩
def j886 : Cert (B12 25 0x4) := ⟨j885.1, by decide +kernel⟩
def j887 : Cert (B12 25 0x8) := ⟨j886.1, by decide +kernel⟩
def j888 : Cert (B12 25 0x200) := ⟨j887.1, by decide +kernel⟩
def j889 : Cert (B 1 25 0x800) := ⟨j888.1, by decide +kernel⟩
def j890 : Cert (B 2 25 0x800) := ⟨j889.1, by decide +kernel⟩
def j891 : Cert (B12 25 0x1000) := ⟨j890.1, by decide +kernel⟩
def j892 : Cert (B12 25 0x2000) := ⟨j891.1, by decide +kernel⟩
def j893 : Cert (B 1 25 0x20000) := ⟨j892.1, by decide +kernel⟩
def j894 : Cert (B 2 25 0x20000) := ⟨j893.1, by decide +kernel⟩
def j895 : Cert (B12 25 0x40000) := ⟨j894.1, by decide +kernel⟩
def j896 : Cert (B12 25 0x80000) := ⟨j895.1, by decide +kernel⟩
def j897 : Cert (B12 25 0x1000000) := ⟨j896.1, by decide +kernel⟩
def j898 : Cert (B12 25 0x2000000) := ⟨j897.1, by decide +kernel⟩
def j899 : Cert (B12 25 0x4000000) := ⟨j898.1, by decide +kernel⟩
def j900 : Cert (B 1 25 0x20000000) := ⟨j899.1, by decide +kernel⟩
def j901 : Cert (B 2 25 0x20000000) := ⟨j900.1, by decide +kernel⟩
def j902 : Cert (B12 25 0x1d8f1c5f0) := ⟨j901.1, by decide +kernel⟩
def j903 : Cert (M12 25 0) := ⟨j902.1, by decide +kernel⟩
def j904 : Cert (M12 25 1) := ⟨j903.1, by decide +kernel⟩
def j905 : Cert (M12 25 2) := ⟨j904.1, by decide +kernel⟩
def j906 : Cert (M 1 25 3) := ⟨j905.1, by decide +kernel⟩
def j907 : Cert (M 2 25 3) := ⟨j906.1, by decide +kernel⟩
def j908 : Cert (M12 25 4) := ⟨j907.1, by decide +kernel⟩
def j909 : Cert (M12 25 5) := ⟨j908.1, by decide +kernel⟩
def j910 : Cert (M12 25 6) := ⟨j909.1, by decide +kernel⟩
def j911 : Cert (M12 25 7) := ⟨j910.1, by decide +kernel⟩
def j912 : Cert (M12 25 8) := ⟨j911.1, by decide +kernel⟩
def j913 : Cert (M12 25 9) := ⟨j912.1, by decide +kernel⟩
def j914 : Cert (M12 25 10) := ⟨j913.1, by decide +kernel⟩
def j915 : Cert (M12 25 11) := ⟨j914.1, by decide +kernel⟩
def j916 : Cert (M12 25 12) := ⟨j915.1, by decide +kernel⟩
def j917 : Cert (M12 25 13) := ⟨j916.1, by decide +kernel⟩
def j918 : Cert (M12 25 14) := ⟨j917.1, by decide +kernel⟩
def j919 : Cert (M 1 25 15) := ⟨j918.1, by decide +kernel⟩
def j920 : Cert (M 2 25 15) := ⟨j919.1, by decide +kernel⟩
def v1_25 : Cert (continuation 1 25) := ⟨j920.1, look1FullJoin (joinB 1 25 (lf j884.2) (lf j885.2) (lf j886.2) (lf j887.2) (lf j888.2) j889.2 (lf j891.2) (lf j892.2) j893.2 (lf j895.2) (lf j896.2) (lf j897.2) (lf j898.2) (lf j899.2) j900.2 (lf j902.2)) (joinM 1 25 (lf j903.2) (lf j904.2) (lf j905.2) j906.2 (lf j908.2) (lf j909.2) (lf j910.2) (lf j911.2) (lf j912.2) (lf j913.2) (lf j914.2) (lf j915.2) (lf j916.2) (lf j917.2) (lf j918.2) j919.2)⟩
def v2_25 : Cert (continuation 2 25) := ⟨v1_25.1, look1FullJoin (joinB 2 25 (rf j884.2) (rf j885.2) (rf j886.2) (rf j887.2) (rf j888.2) j890.2 (rf j891.2) (rf j892.2) j894.2 (rf j895.2) (rf j896.2) (rf j897.2) (rf j898.2) (rf j899.2) j901.2 (rf j902.2)) (joinM 2 25 (rf j903.2) (rf j904.2) (rf j905.2) j907.2 (rf j908.2) (rf j909.2) (rf j910.2) (rf j911.2) (rf j912.2) (rf j913.2) (rf j914.2) (rf j915.2) (rf j916.2) (rf j917.2) (rf j918.2) j920.2)⟩
def j921 : Cert (B12 26 0x1) := ⟨v2_25.1, by decide +kernel⟩
def j922 : Cert (B12 26 0x2) := ⟨j921.1, by decide +kernel⟩
def j923 : Cert (B12 26 0x4) := ⟨j922.1, by decide +kernel⟩
def j924 : Cert (B12 26 0x8) := ⟨j923.1, by decide +kernel⟩
def j925 : Cert (B12 26 0x200) := ⟨j924.1, by decide +kernel⟩
def j926 : Cert (B12 26 0x800) := ⟨j925.1, by decide +kernel⟩
def j927 : Cert (B12 26 0x1000) := ⟨j926.1, by decide +kernel⟩
def j928 : Cert (B12 26 0x2000) := ⟨j927.1, by decide +kernel⟩
def j929 : Cert (B12 26 0x20000) := ⟨j928.1, by decide +kernel⟩
def j930 : Cert (B12 26 0x40000) := ⟨j929.1, by decide +kernel⟩
def j931 : Cert (B12 26 0x80000) := ⟨j930.1, by decide +kernel⟩
def j932 : Cert (B12 26 0x1000000) := ⟨j931.1, by decide +kernel⟩
def j933 : Cert (B12 26 0x2000000) := ⟨j932.1, by decide +kernel⟩
def j934 : Cert (B12 26 0x4000000) := ⟨j933.1, by decide +kernel⟩
def j935 : Cert (B12 26 0x20000000) := ⟨j934.1, by decide +kernel⟩
def j936 : Cert (B12 26 0x1d8f1c5f0) := ⟨j935.1, by decide +kernel⟩
def j937 : Cert (M12 26 0) := ⟨j936.1, by decide +kernel⟩
def j938 : Cert (M12 26 1) := ⟨j937.1, by decide +kernel⟩
def j939 : Cert (M12 26 2) := ⟨j938.1, by decide +kernel⟩
def j940 : Cert (M12 26 3) := ⟨j939.1, by decide +kernel⟩
def j941 : Cert (M12 26 4) := ⟨j940.1, by decide +kernel⟩
def j942 : Cert (M12 26 5) := ⟨j941.1, by decide +kernel⟩
def j943 : Cert (M12 26 6) := ⟨j942.1, by decide +kernel⟩
def j944 : Cert (M12 26 7) := ⟨j943.1, by decide +kernel⟩
def j945 : Cert (M12 26 8) := ⟨j944.1, by decide +kernel⟩
def j946 : Cert (M12 26 9) := ⟨j945.1, by decide +kernel⟩
def j947 : Cert (M12 26 10) := ⟨j946.1, by decide +kernel⟩
def j948 : Cert (M12 26 11) := ⟨j947.1, by decide +kernel⟩
def j949 : Cert (M12 26 12) := ⟨j948.1, by decide +kernel⟩
def j950 : Cert (M12 26 13) := ⟨j949.1, by decide +kernel⟩
def j951 : Cert (M12 26 14) := ⟨j950.1, by decide +kernel⟩
def j952 : Cert (M12 26 15) := ⟨j951.1, by decide +kernel⟩
def v1_26 : Cert (continuation 1 26) := ⟨j952.1, look1FullJoin (joinB 1 26 (lf j921.2) (lf j922.2) (lf j923.2) (lf j924.2) (lf j925.2) (lf j926.2) (lf j927.2) (lf j928.2) (lf j929.2) (lf j930.2) (lf j931.2) (lf j932.2) (lf j933.2) (lf j934.2) (lf j935.2) (lf j936.2)) (joinM 1 26 (lf j937.2) (lf j938.2) (lf j939.2) (lf j940.2) (lf j941.2) (lf j942.2) (lf j943.2) (lf j944.2) (lf j945.2) (lf j946.2) (lf j947.2) (lf j948.2) (lf j949.2) (lf j950.2) (lf j951.2) (lf j952.2))⟩
def v2_26 : Cert (continuation 2 26) := ⟨v1_26.1, look1FullJoin (joinB 2 26 (rf j921.2) (rf j922.2) (rf j923.2) (rf j924.2) (rf j925.2) (rf j926.2) (rf j927.2) (rf j928.2) (rf j929.2) (rf j930.2) (rf j931.2) (rf j932.2) (rf j933.2) (rf j934.2) (rf j935.2) (rf j936.2)) (joinM 2 26 (rf j937.2) (rf j938.2) (rf j939.2) (rf j940.2) (rf j941.2) (rf j942.2) (rf j943.2) (rf j944.2) (rf j945.2) (rf j946.2) (rf j947.2) (rf j948.2) (rf j949.2) (rf j950.2) (rf j951.2) (rf j952.2))⟩
def j953 : Cert (B12 27 0x1) := ⟨v2_26.1, by decide +kernel⟩
def j954 : Cert (B12 27 0x2) := ⟨j953.1, by decide +kernel⟩
def j955 : Cert (B12 27 0x4) := ⟨j954.1, by decide +kernel⟩
def j956 : Cert (B12 27 0x8) := ⟨j955.1, by decide +kernel⟩
def j957 : Cert (B12 27 0x200) := ⟨j956.1, by decide +kernel⟩
def j958 : Cert (B12 27 0x800) := ⟨j957.1, by decide +kernel⟩
def j959 : Cert (B 1 27 0x1000) := ⟨j958.1, by decide +kernel⟩
def j960 : Cert (B 2 27 0x1000) := ⟨j959.1, by decide +kernel⟩
def j961 : Cert (B12 27 0x2000) := ⟨j960.1, by decide +kernel⟩
def j962 : Cert (B 1 27 0x20000) := ⟨j961.1, by decide +kernel⟩
def j963 : Cert (B 2 27 0x20000) := ⟨j962.1, by decide +kernel⟩
def j964 : Cert (B12 27 0x40000) := ⟨j963.1, by decide +kernel⟩
def j965 : Cert (B12 27 0x80000) := ⟨j964.1, by decide +kernel⟩
def j966 : Cert (B12 27 0x1000000) := ⟨j965.1, by decide +kernel⟩
def j967 : Cert (B12 27 0x2000000) := ⟨j966.1, by decide +kernel⟩
def j968 : Cert (B12 27 0x4000000) := ⟨j967.1, by decide +kernel⟩
def j969 : Cert (B12 27 0x20000000) := ⟨j968.1, by decide +kernel⟩
def j970 : Cert (B12 27 0x1d8f1c5f0) := ⟨j969.1, by decide +kernel⟩
def j971 : Cert (M 1 27 0) := ⟨j970.1, by decide +kernel⟩
def j972 : Cert (M 2 27 0) := ⟨j971.1, by decide +kernel⟩
def j973 : Cert (M12 27 1) := ⟨j972.1, by decide +kernel⟩
def j974 : Cert (M12 27 2) := ⟨j973.1, by decide +kernel⟩
def j975 : Cert (M12 27 3) := ⟨j974.1, by decide +kernel⟩
def j976 : Cert (M12 27 4) := ⟨j975.1, by decide +kernel⟩
def j977 : Cert (M12 27 5) := ⟨j976.1, by decide +kernel⟩
def j978 : Cert (M12 27 6) := ⟨j977.1, by decide +kernel⟩
def j979 : Cert (M12 27 7) := ⟨j978.1, by decide +kernel⟩
def j980 : Cert (M12 27 8) := ⟨j979.1, by decide +kernel⟩
def j981 : Cert (M12 27 9) := ⟨j980.1, by decide +kernel⟩
def j982 : Cert (M12 27 10) := ⟨j981.1, by decide +kernel⟩
def j983 : Cert (M12 27 11) := ⟨j982.1, by decide +kernel⟩
def j984 : Cert (M12 27 12) := ⟨j983.1, by decide +kernel⟩
def j985 : Cert (M12 27 13) := ⟨j984.1, by decide +kernel⟩
def j986 : Cert (M12 27 14) := ⟨j985.1, by decide +kernel⟩
def j987 : Cert (M12 27 15) := ⟨j986.1, by decide +kernel⟩
def v1_27 : Cert (continuation 1 27) := ⟨j987.1, look1FullJoin (joinB 1 27 (lf j953.2) (lf j954.2) (lf j955.2) (lf j956.2) (lf j957.2) (lf j958.2) j959.2 (lf j961.2) j962.2 (lf j964.2) (lf j965.2) (lf j966.2) (lf j967.2) (lf j968.2) (lf j969.2) (lf j970.2)) (joinM 1 27 j971.2 (lf j973.2) (lf j974.2) (lf j975.2) (lf j976.2) (lf j977.2) (lf j978.2) (lf j979.2) (lf j980.2) (lf j981.2) (lf j982.2) (lf j983.2) (lf j984.2) (lf j985.2) (lf j986.2) (lf j987.2))⟩
def v2_27 : Cert (continuation 2 27) := ⟨v1_27.1, look1FullJoin (joinB 2 27 (rf j953.2) (rf j954.2) (rf j955.2) (rf j956.2) (rf j957.2) (rf j958.2) j960.2 (rf j961.2) j963.2 (rf j964.2) (rf j965.2) (rf j966.2) (rf j967.2) (rf j968.2) (rf j969.2) (rf j970.2)) (joinM 2 27 j972.2 (rf j973.2) (rf j974.2) (rf j975.2) (rf j976.2) (rf j977.2) (rf j978.2) (rf j979.2) (rf j980.2) (rf j981.2) (rf j982.2) (rf j983.2) (rf j984.2) (rf j985.2) (rf j986.2) (rf j987.2))⟩
def j988 : Cert (B12 28 0x1) := ⟨v2_27.1, by decide +kernel⟩
def j989 : Cert (B12 28 0x2) := ⟨j988.1, by decide +kernel⟩
def j990 : Cert (B12 28 0x4) := ⟨j989.1, by decide +kernel⟩
def j991 : Cert (B12 28 0x8) := ⟨j990.1, by decide +kernel⟩
def j992 : Cert (B12 28 0x200) := ⟨j991.1, by decide +kernel⟩
def j993 : Cert (B12 28 0x800) := ⟨j992.1, by decide +kernel⟩
def j994 : Cert (B12 28 0x1000) := ⟨j993.1, by decide +kernel⟩
def j995 : Cert (B12 28 0x2000) := ⟨j994.1, by decide +kernel⟩
def j996 : Cert (B12 28 0x20000) := ⟨j995.1, by decide +kernel⟩
def j997 : Cert (B12 28 0x40000) := ⟨j996.1, by decide +kernel⟩
def j998 : Cert (B12 28 0x80000) := ⟨j997.1, by decide +kernel⟩
def j999 : Cert (B12 28 0x1000000) := ⟨j998.1, by decide +kernel⟩
def j1000 : Cert (B12 28 0x2000000) := ⟨j999.1, by decide +kernel⟩
def j1001 : Cert (B12 28 0x4000000) := ⟨j1000.1, by decide +kernel⟩
def j1002 : Cert (B12 28 0x20000000) := ⟨j1001.1, by decide +kernel⟩
def j1003 : Cert (B12 28 0x1d8f1c5f0) := ⟨j1002.1, by decide +kernel⟩
def j1004 : Cert (M12 28 0) := ⟨j1003.1, by decide +kernel⟩
def j1005 : Cert (M12 28 1) := ⟨j1004.1, by decide +kernel⟩
def j1006 : Cert (M12 28 2) := ⟨j1005.1, by decide +kernel⟩
def j1007 : Cert (M12 28 3) := ⟨j1006.1, by decide +kernel⟩
def j1008 : Cert (M12 28 4) := ⟨j1007.1, by decide +kernel⟩
def j1009 : Cert (M12 28 5) := ⟨j1008.1, by decide +kernel⟩
def j1010 : Cert (M 1 28 6) := ⟨j1009.1, by decide +kernel⟩
def j1011 : Cert (M 2 28 6) := ⟨j1010.1, by decide +kernel⟩
def j1012 : Cert (M12 28 7) := ⟨j1011.1, by decide +kernel⟩
def j1013 : Cert (M12 28 8) := ⟨j1012.1, by decide +kernel⟩
def j1014 : Cert (M12 28 9) := ⟨j1013.1, by decide +kernel⟩
def j1015 : Cert (M12 28 10) := ⟨j1014.1, by decide +kernel⟩
def j1016 : Cert (M12 28 11) := ⟨j1015.1, by decide +kernel⟩
def j1017 : Cert (M12 28 12) := ⟨j1016.1, by decide +kernel⟩
def j1018 : Cert (M12 28 13) := ⟨j1017.1, by decide +kernel⟩
def j1019 : Cert (M12 28 14) := ⟨j1018.1, by decide +kernel⟩
def j1020 : Cert (M12 28 15) := ⟨j1019.1, by decide +kernel⟩
def v1_28 : Cert (continuation 1 28) := ⟨j1020.1, look1FullJoin (joinB 1 28 (lf j988.2) (lf j989.2) (lf j990.2) (lf j991.2) (lf j992.2) (lf j993.2) (lf j994.2) (lf j995.2) (lf j996.2) (lf j997.2) (lf j998.2) (lf j999.2) (lf j1000.2) (lf j1001.2) (lf j1002.2) (lf j1003.2)) (joinM 1 28 (lf j1004.2) (lf j1005.2) (lf j1006.2) (lf j1007.2) (lf j1008.2) (lf j1009.2) j1010.2 (lf j1012.2) (lf j1013.2) (lf j1014.2) (lf j1015.2) (lf j1016.2) (lf j1017.2) (lf j1018.2) (lf j1019.2) (lf j1020.2))⟩
def v2_28 : Cert (continuation 2 28) := ⟨v1_28.1, look1FullJoin (joinB 2 28 (rf j988.2) (rf j989.2) (rf j990.2) (rf j991.2) (rf j992.2) (rf j993.2) (rf j994.2) (rf j995.2) (rf j996.2) (rf j997.2) (rf j998.2) (rf j999.2) (rf j1000.2) (rf j1001.2) (rf j1002.2) (rf j1003.2)) (joinM 2 28 (rf j1004.2) (rf j1005.2) (rf j1006.2) (rf j1007.2) (rf j1008.2) (rf j1009.2) j1011.2 (rf j1012.2) (rf j1013.2) (rf j1014.2) (rf j1015.2) (rf j1016.2) (rf j1017.2) (rf j1018.2) (rf j1019.2) (rf j1020.2))⟩
def j1021 : Cert (B12 29 0x1) := ⟨v2_28.1, by decide +kernel⟩
def j1022 : Cert (B12 29 0x2) := ⟨j1021.1, by decide +kernel⟩
def j1023 : Cert (B12 29 0x4) := ⟨j1022.1, by decide +kernel⟩
def j1024 : Cert (B12 29 0x8) := ⟨j1023.1, by decide +kernel⟩
def j1025 : Cert (B12 29 0x200) := ⟨j1024.1, by decide +kernel⟩
def j1026 : Cert (B12 29 0x800) := ⟨j1025.1, by decide +kernel⟩
def j1027 : Cert (B12 29 0x1000) := ⟨j1026.1, by decide +kernel⟩
def j1028 : Cert (B12 29 0x2000) := ⟨j1027.1, by decide +kernel⟩
def j1029 : Cert (B12 29 0x20000) := ⟨j1028.1, by decide +kernel⟩
def j1030 : Cert (B12 29 0x40000) := ⟨j1029.1, by decide +kernel⟩
def j1031 : Cert (B12 29 0x80000) := ⟨j1030.1, by decide +kernel⟩
def j1032 : Cert (B12 29 0x1000000) := ⟨j1031.1, by decide +kernel⟩
def j1033 : Cert (B 1 29 0x2000000) := ⟨j1032.1, by decide +kernel⟩
def j1034 : Cert (B 2 29 0x2000000) := ⟨j1033.1, by decide +kernel⟩
def j1035 : Cert (B12 29 0x4000000) := ⟨j1034.1, by decide +kernel⟩
def j1036 : Cert (B12 29 0x20000000) := ⟨j1035.1, by decide +kernel⟩
def j1037 : Cert (B12 29 0x1d8f1c5f0) := ⟨j1036.1, by decide +kernel⟩
def j1038 : Cert (M12 29 0) := ⟨j1037.1, by decide +kernel⟩
def j1039 : Cert (M12 29 1) := ⟨j1038.1, by decide +kernel⟩
def j1040 : Cert (M12 29 2) := ⟨j1039.1, by decide +kernel⟩
def j1041 : Cert (M12 29 3) := ⟨j1040.1, by decide +kernel⟩
def j1042 : Cert (M12 29 4) := ⟨j1041.1, by decide +kernel⟩
def j1043 : Cert (M12 29 5) := ⟨j1042.1, by decide +kernel⟩
def j1044 : Cert (M12 29 6) := ⟨j1043.1, by decide +kernel⟩
def j1045 : Cert (M12 29 7) := ⟨j1044.1, by decide +kernel⟩
def j1046 : Cert (M12 29 8) := ⟨j1045.1, by decide +kernel⟩
def j1047 : Cert (M12 29 9) := ⟨j1046.1, by decide +kernel⟩
def j1048 : Cert (M12 29 10) := ⟨j1047.1, by decide +kernel⟩
def j1049 : Cert (M12 29 11) := ⟨j1048.1, by decide +kernel⟩
def j1050 : Cert (M12 29 12) := ⟨j1049.1, by decide +kernel⟩
def j1051 : Cert (M12 29 13) := ⟨j1050.1, by decide +kernel⟩
def j1052 : Cert (M12 29 14) := ⟨j1051.1, by decide +kernel⟩
def j1053 : Cert (M12 29 15) := ⟨j1052.1, by decide +kernel⟩
def v1_29 : Cert (continuation 1 29) := ⟨j1053.1, look1FullJoin (joinB 1 29 (lf j1021.2) (lf j1022.2) (lf j1023.2) (lf j1024.2) (lf j1025.2) (lf j1026.2) (lf j1027.2) (lf j1028.2) (lf j1029.2) (lf j1030.2) (lf j1031.2) (lf j1032.2) j1033.2 (lf j1035.2) (lf j1036.2) (lf j1037.2)) (joinM 1 29 (lf j1038.2) (lf j1039.2) (lf j1040.2) (lf j1041.2) (lf j1042.2) (lf j1043.2) (lf j1044.2) (lf j1045.2) (lf j1046.2) (lf j1047.2) (lf j1048.2) (lf j1049.2) (lf j1050.2) (lf j1051.2) (lf j1052.2) (lf j1053.2))⟩
def v2_29 : Cert (continuation 2 29) := ⟨v1_29.1, look1FullJoin (joinB 2 29 (rf j1021.2) (rf j1022.2) (rf j1023.2) (rf j1024.2) (rf j1025.2) (rf j1026.2) (rf j1027.2) (rf j1028.2) (rf j1029.2) (rf j1030.2) (rf j1031.2) (rf j1032.2) j1034.2 (rf j1035.2) (rf j1036.2) (rf j1037.2)) (joinM 2 29 (rf j1038.2) (rf j1039.2) (rf j1040.2) (rf j1041.2) (rf j1042.2) (rf j1043.2) (rf j1044.2) (rf j1045.2) (rf j1046.2) (rf j1047.2) (rf j1048.2) (rf j1049.2) (rf j1050.2) (rf j1051.2) (rf j1052.2) (rf j1053.2))⟩
end deepCertificates
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c0_w : { _u : Unit // chk [] rt 0 13 1 0x1 0 = false } := ⟨v2_29.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_0]; exact v1_0.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_1]; exact v1_1.2))⟩
theorem k13t1c0 : chk [] rt 0 13 1 0x1 0 = false := k13t1c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c1_w : { _u : Unit // chk [] rt 0 13 1 0x2 0 = false } := ⟨k13t1c0_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_2]; exact v1_2.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_3]; exact v1_3.2))⟩
theorem k13t1c1 : chk [] rt 0 13 1 0x2 0 = false := k13t1c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c2_w : { _u : Unit // chk [] rt 0 13 1 0x4 0 = false } := ⟨k13t1c1_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_4]; exact v1_4.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_5]; exact v1_5.2))⟩
theorem k13t1c2 : chk [] rt 0 13 1 0x4 0 = false := k13t1c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c3_w : { _u : Unit // chk [] rt 0 13 1 0x8 0 = false } := ⟨k13t1c2_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_6]; exact v1_6.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_7]; exact v1_7.2))⟩
theorem k13t1c3 : chk [] rt 0 13 1 0x8 0 = false := k13t1c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c4_w : { _u : Unit // chk [] rt 0 13 1 0x200 0 = false } := ⟨k13t1c3_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_8]; exact v1_8.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_9]; exact v1_9.2))⟩
theorem k13t1c4 : chk [] rt 0 13 1 0x200 0 = false := k13t1c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c5_w : { _u : Unit // chk [] rt 0 13 1 0x800 0 = false } := ⟨k13t1c4_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_10]; exact v1_10.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_11]; exact v1_11.2))⟩
theorem k13t1c5 : chk [] rt 0 13 1 0x800 0 = false := k13t1c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c6_w : { _u : Unit // chk [] rt 0 13 1 0x1000 0 = false } := ⟨k13t1c5_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_12]; exact v1_12.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_13]; exact v1_13.2))⟩
theorem k13t1c6 : chk [] rt 0 13 1 0x1000 0 = false := k13t1c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c7_w : { _u : Unit // chk [] rt 0 13 1 0x2000 0 = false } := ⟨k13t1c6_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_14]; exact v1_14.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_15]; exact v1_15.2))⟩
theorem k13t1c7 : chk [] rt 0 13 1 0x2000 0 = false := k13t1c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c8_w : { _u : Unit // chk [] rt 0 13 1 0x20000 0 = false } := ⟨k13t1c7_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_16]; exact v1_16.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_17]; exact v1_17.2))⟩
theorem k13t1c8 : chk [] rt 0 13 1 0x20000 0 = false := k13t1c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c9_w : { _u : Unit // chk [] rt 0 13 1 0x40000 0 = false } := ⟨k13t1c8_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_18]; exact v1_18.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_19]; exact v1_19.2))⟩
theorem k13t1c9 : chk [] rt 0 13 1 0x40000 0 = false := k13t1c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c10_w : { _u : Unit // chk [] rt 0 13 1 0x80000 0 = false } := ⟨k13t1c9_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_20]; exact v1_20.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_21]; exact v1_21.2))⟩
theorem k13t1c10 : chk [] rt 0 13 1 0x80000 0 = false := k13t1c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c11_w : { _u : Unit // chk [] rt 0 13 1 0x1000000 0 = false } := ⟨k13t1c10_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_22]; exact v1_22.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_23]; exact v1_23.2))⟩
theorem k13t1c11 : chk [] rt 0 13 1 0x1000000 0 = false := k13t1c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c12_w : { _u : Unit // chk [] rt 0 13 1 0x2000000 0 = false } := ⟨k13t1c11_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_24]; exact v1_24.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_25]; exact v1_25.2))⟩
theorem k13t1c12 : chk [] rt 0 13 1 0x2000000 0 = false := k13t1c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c13_w : { _u : Unit // chk [] rt 0 13 1 0x4000000 0 = false } := ⟨k13t1c12_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_26]; exact v1_26.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_27]; exact v1_27.2))⟩
theorem k13t1c13 : chk [] rt 0 13 1 0x4000000 0 = false := k13t1c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c14_w : { _u : Unit // chk [] rt 0 13 1 0x20000000 0 = false } := ⟨k13t1c13_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_28]; exact v1_28.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_1_29]; exact v1_29.2))⟩
theorem k13t1c14 : chk [] rt 0 13 1 0x20000000 0 = false := k13t1c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c15_w : { _u : Unit // chk [] rt 0 13 1 0x1d8f1c5f0 0 = false } := ⟨k13t1c14_w.1, by decide +kernel⟩
theorem k13t1c15 : chk [] rt 0 13 1 0x1d8f1c5f0 0 = false := k13t1c15_w.2
noncomputable section unaryCertificates1
def j1054 : Cert (U 1 0) := ⟨k13t1c15_w.1, by decide +kernel⟩
def j1055 : Cert (U 1 1) := ⟨j1054.1, by decide +kernel⟩
def j1056 : Cert (U 1 2) := ⟨j1055.1, by decide +kernel⟩
def j1057 : Cert (U 1 3) := ⟨j1056.1, by decide +kernel⟩
def j1058 : Cert (U 1 4) := ⟨j1057.1, by decide +kernel⟩
def j1059 : Cert (U 1 5) := ⟨j1058.1, by decide +kernel⟩
def j1060 : Cert (U 1 6) := ⟨j1059.1, by decide +kernel⟩
def j1061 : Cert (U 1 7) := ⟨j1060.1, by decide +kernel⟩
def j1062 : Cert (U 1 8) := ⟨j1061.1, by decide +kernel⟩
def j1063 : Cert (U 1 9) := ⟨j1062.1, by decide +kernel⟩
def j1064 : Cert (U 1 10) := ⟨j1063.1, by decide +kernel⟩
def j1065 : Cert (U 1 11) := ⟨j1064.1, by decide +kernel⟩
def j1066 : Cert (U 1 12) := ⟨j1065.1, by decide +kernel⟩
def j1067 : Cert (U 1 13) := ⟨j1066.1, by decide +kernel⟩
def j1068 : Cert (U 1 14) := ⟨j1067.1, by decide +kernel⟩
def j1069 : Cert (U 1 15) := ⟨j1068.1, by decide +kernel⟩
def j1070 : Cert (U 1 16) := ⟨j1069.1, by decide +kernel⟩
def j1071 : Cert (U 1 17) := ⟨j1070.1, by decide +kernel⟩
def j1072 : Cert (U 1 18) := ⟨j1071.1, by decide +kernel⟩
def j1073 : Cert (U 1 19) := ⟨j1072.1, by decide +kernel⟩
def j1074 : Cert (U 1 20) := ⟨j1073.1, by decide +kernel⟩
def j1075 : Cert (U 1 21) := ⟨j1074.1, by decide +kernel⟩
def j1076 : Cert (U 1 22) := ⟨j1075.1, by decide +kernel⟩
def j1077 : Cert (U 1 23) := ⟨j1076.1, by decide +kernel⟩
def j1078 : Cert (U 1 24) := ⟨j1077.1, by decide +kernel⟩
def j1079 : Cert (U 1 25) := ⟨j1078.1, by decide +kernel⟩
def j1080 : Cert (U 1 26) := ⟨j1079.1, by decide +kernel⟩
def j1081 : Cert (U 1 27) := ⟨j1080.1, by decide +kernel⟩
def j1082 : Cert (U 1 28) := ⟨j1081.1, by decide +kernel⟩
def j1083 : Cert (U 1 29) := ⟨j1082.1, by decide +kernel⟩
def j1084 : Cert (U 1 30) := ⟨j1083.1, by decide +kernel⟩
def j1085 : Cert (U 1 31) := ⟨j1084.1, by decide +kernel⟩
end unaryCertificates1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t1c16_w : { _u : Unit // chk [] rt 0 13 1 0x0 1 = false } := ⟨j1085.1, by rw [←ExactUnarySplit.sliceCheck_all, uRoot1]; unfold unaryContinuation; rw [ExactUnarySplit.sliceMove_all]; exact joinU 1 j1054.2 j1055.2 j1056.2 j1057.2 j1058.2 j1059.2 j1060.2 j1061.2 j1062.2 j1063.2 j1064.2 j1065.2 j1066.2 j1067.2 j1068.2 j1069.2 j1070.2 j1071.2 j1072.2 j1073.2 j1074.2 j1075.2 j1076.2 j1077.2 j1078.2 j1079.2 j1080.2 j1081.2 j1082.2 j1083.2 j1084.2 j1085.2⟩
theorem k13t1c16 : chk [] rt 0 13 1 0x0 1 = false := k13t1c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t1full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k13t1 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 1 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k13t1full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k13t1c0
  · subst p; exact k13t1c1
  · subst p; exact k13t1c2
  · subst p; exact k13t1c3
  · subst p; exact k13t1c4
  · subst p; exact k13t1c5
  · subst p; exact k13t1c6
  · subst p; exact k13t1c7
  · subst p; exact k13t1c8
  · subst p; exact k13t1c9
  · subst p; exact k13t1c10
  · subst p; exact k13t1c11
  · subst p; exact k13t1c12
  · subst p; exact k13t1c13
  · subst p; exact k13t1c14
  · subst p; exact k13t1c15
  · subst p; exact k13t1c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c0_w : { _u : Unit // chk [] rt 0 13 2 0x1 0 = false } := ⟨k13t1c16_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_0]; exact v2_0.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_1]; exact v2_1.2))⟩
theorem k13t2c0 : chk [] rt 0 13 2 0x1 0 = false := k13t2c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c1_w : { _u : Unit // chk [] rt 0 13 2 0x2 0 = false } := ⟨k13t2c0_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_2]; exact v2_2.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_3]; exact v2_3.2))⟩
theorem k13t2c1 : chk [] rt 0 13 2 0x2 0 = false := k13t2c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c2_w : { _u : Unit // chk [] rt 0 13 2 0x4 0 = false } := ⟨k13t2c1_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_4]; exact v2_4.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_5]; exact v2_5.2))⟩
theorem k13t2c2 : chk [] rt 0 13 2 0x4 0 = false := k13t2c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c3_w : { _u : Unit // chk [] rt 0 13 2 0x8 0 = false } := ⟨k13t2c2_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_6]; exact v2_6.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_7]; exact v2_7.2))⟩
theorem k13t2c3 : chk [] rt 0 13 2 0x8 0 = false := k13t2c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c4_w : { _u : Unit // chk [] rt 0 13 2 0x200 0 = false } := ⟨k13t2c3_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_8]; exact v2_8.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_9]; exact v2_9.2))⟩
theorem k13t2c4 : chk [] rt 0 13 2 0x200 0 = false := k13t2c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c5_w : { _u : Unit // chk [] rt 0 13 2 0x800 0 = false } := ⟨k13t2c4_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_10]; exact v2_10.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_11]; exact v2_11.2))⟩
theorem k13t2c5 : chk [] rt 0 13 2 0x800 0 = false := k13t2c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c6_w : { _u : Unit // chk [] rt 0 13 2 0x1000 0 = false } := ⟨k13t2c5_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_12]; exact v2_12.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_13]; exact v2_13.2))⟩
theorem k13t2c6 : chk [] rt 0 13 2 0x1000 0 = false := k13t2c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c7_w : { _u : Unit // chk [] rt 0 13 2 0x2000 0 = false } := ⟨k13t2c6_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_14]; exact v2_14.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_15]; exact v2_15.2))⟩
theorem k13t2c7 : chk [] rt 0 13 2 0x2000 0 = false := k13t2c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c8_w : { _u : Unit // chk [] rt 0 13 2 0x20000 0 = false } := ⟨k13t2c7_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_16]; exact v2_16.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_17]; exact v2_17.2))⟩
theorem k13t2c8 : chk [] rt 0 13 2 0x20000 0 = false := k13t2c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c9_w : { _u : Unit // chk [] rt 0 13 2 0x40000 0 = false } := ⟨k13t2c8_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_18]; exact v2_18.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_19]; exact v2_19.2))⟩
theorem k13t2c9 : chk [] rt 0 13 2 0x40000 0 = false := k13t2c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c10_w : { _u : Unit // chk [] rt 0 13 2 0x80000 0 = false } := ⟨k13t2c9_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_20]; exact v2_20.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_21]; exact v2_21.2))⟩
theorem k13t2c10 : chk [] rt 0 13 2 0x80000 0 = false := k13t2c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c11_w : { _u : Unit // chk [] rt 0 13 2 0x1000000 0 = false } := ⟨k13t2c10_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_22]; exact v2_22.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_23]; exact v2_23.2))⟩
theorem k13t2c11 : chk [] rt 0 13 2 0x1000000 0 = false := k13t2c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c12_w : { _u : Unit // chk [] rt 0 13 2 0x2000000 0 = false } := ⟨k13t2c11_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_24]; exact v2_24.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_25]; exact v2_25.2))⟩
theorem k13t2c12 : chk [] rt 0 13 2 0x2000000 0 = false := k13t2c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c13_w : { _u : Unit // chk [] rt 0 13 2 0x4000000 0 = false } := ⟨k13t2c12_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_26]; exact v2_26.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_27]; exact v2_27.2))⟩
theorem k13t2c13 : chk [] rt 0 13 2 0x4000000 0 = false := k13t2c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c14_w : { _u : Unit // chk [] rt 0 13 2 0x20000000 0 = false } := ⟨k13t2c13_w.1, BinarySplit.binaryJoin (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_28]; exact v2_28.2)) (RetentionSplit.bucketsJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [←callback_eq, cb_2_29]; exact v2_29.2))⟩
theorem k13t2c14 : chk [] rt 0 13 2 0x20000000 0 = false := k13t2c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c15_w : { _u : Unit // chk [] rt 0 13 2 0x1d8f1c5f0 0 = false } := ⟨k13t2c14_w.1, by decide +kernel⟩
theorem k13t2c15 : chk [] rt 0 13 2 0x1d8f1c5f0 0 = false := k13t2c15_w.2
noncomputable section unaryCertificates2
def j1086 : Cert (U 2 0) := ⟨k13t2c15_w.1, by decide +kernel⟩
def j1087 : Cert (U 2 1) := ⟨j1086.1, by decide +kernel⟩
def j1088 : Cert (U 2 2) := ⟨j1087.1, by decide +kernel⟩
def j1089 : Cert (U 2 3) := ⟨j1088.1, by decide +kernel⟩
def j1090 : Cert (U 2 4) := ⟨j1089.1, by decide +kernel⟩
def j1091 : Cert (U 2 5) := ⟨j1090.1, by decide +kernel⟩
def j1092 : Cert (U 2 6) := ⟨j1091.1, by decide +kernel⟩
def j1093 : Cert (U 2 7) := ⟨j1092.1, by decide +kernel⟩
def j1094 : Cert (U 2 8) := ⟨j1093.1, by decide +kernel⟩
def j1095 : Cert (U 2 9) := ⟨j1094.1, by decide +kernel⟩
def j1096 : Cert (U 2 10) := ⟨j1095.1, by decide +kernel⟩
def j1097 : Cert (U 2 11) := ⟨j1096.1, by decide +kernel⟩
def j1098 : Cert (U 2 12) := ⟨j1097.1, by decide +kernel⟩
def j1099 : Cert (U 2 13) := ⟨j1098.1, by decide +kernel⟩
def j1100 : Cert (U 2 14) := ⟨j1099.1, by decide +kernel⟩
def j1101 : Cert (U 2 15) := ⟨j1100.1, by decide +kernel⟩
def j1102 : Cert (U 2 16) := ⟨j1101.1, by decide +kernel⟩
def j1103 : Cert (U 2 17) := ⟨j1102.1, by decide +kernel⟩
def j1104 : Cert (U 2 18) := ⟨j1103.1, by decide +kernel⟩
def j1105 : Cert (U 2 19) := ⟨j1104.1, by decide +kernel⟩
def j1106 : Cert (U 2 20) := ⟨j1105.1, by decide +kernel⟩
def j1107 : Cert (U 2 21) := ⟨j1106.1, by decide +kernel⟩
def j1108 : Cert (U 2 22) := ⟨j1107.1, by decide +kernel⟩
def j1109 : Cert (U 2 23) := ⟨j1108.1, by decide +kernel⟩
def j1110 : Cert (U 2 24) := ⟨j1109.1, by decide +kernel⟩
def j1111 : Cert (U 2 25) := ⟨j1110.1, by decide +kernel⟩
def j1112 : Cert (U 2 26) := ⟨j1111.1, by decide +kernel⟩
def j1113 : Cert (U 2 27) := ⟨j1112.1, by decide +kernel⟩
def j1114 : Cert (U 2 28) := ⟨j1113.1, by decide +kernel⟩
def j1115 : Cert (U 2 29) := ⟨j1114.1, by decide +kernel⟩
def j1116 : Cert (U 2 30) := ⟨j1115.1, by decide +kernel⟩
def j1117 : Cert (U 2 31) := ⟨j1116.1, by decide +kernel⟩
end unaryCertificates2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t2c16_w : { _u : Unit // chk [] rt 0 13 2 0x0 1 = false } := ⟨j1117.1, by rw [←ExactUnarySplit.sliceCheck_all, uRoot2]; unfold unaryContinuation; rw [ExactUnarySplit.sliceMove_all]; exact joinU 2 j1086.2 j1087.2 j1088.2 j1089.2 j1090.2 j1091.2 j1092.2 j1093.2 j1094.2 j1095.2 j1096.2 j1097.2 j1098.2 j1099.2 j1100.2 j1101.2 j1102.2 j1103.2 j1104.2 j1105.2 j1106.2 j1107.2 j1108.2 j1109.2 j1110.2 j1111.2 j1112.2 j1113.2 j1114.2 j1115.2 j1116.2 j1117.2⟩
theorem k13t2c16 : chk [] rt 0 13 2 0x0 1 = false := k13t2c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t2full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k13t2 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 2 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k13t2full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k13t2c0
  · subst p; exact k13t2c1
  · subst p; exact k13t2c2
  · subst p; exact k13t2c3
  · subst p; exact k13t2c4
  · subst p; exact k13t2c5
  · subst p; exact k13t2c6
  · subst p; exact k13t2c7
  · subst p; exact k13t2c8
  · subst p; exact k13t2c9
  · subst p; exact k13t2c10
  · subst p; exact k13t2c11
  · subst p; exact k13t2c12
  · subst p; exact k13t2c13
  · subst p; exact k13t2c14
  · subst p; exact k13t2c15
  · subst p; exact k13t2c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c0_w : { _u : Unit // chk [] rt 0 13 3 0x1 0 = false } := ⟨k13t2c16_w.1, by decide +kernel⟩
theorem k13t3c0 : chk [] rt 0 13 3 0x1 0 = false := k13t3c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c1_w : { _u : Unit // chk [] rt 0 13 3 0x2 0 = false } := ⟨k13t3c0_w.1, by decide +kernel⟩
theorem k13t3c1 : chk [] rt 0 13 3 0x2 0 = false := k13t3c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c2_w : { _u : Unit // chk [] rt 0 13 3 0x4 0 = false } := ⟨k13t3c1_w.1, by decide +kernel⟩
theorem k13t3c2 : chk [] rt 0 13 3 0x4 0 = false := k13t3c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c3_w : { _u : Unit // chk [] rt 0 13 3 0x8 0 = false } := ⟨k13t3c2_w.1, by decide +kernel⟩
theorem k13t3c3 : chk [] rt 0 13 3 0x8 0 = false := k13t3c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c4_w : { _u : Unit // chk [] rt 0 13 3 0x200 0 = false } := ⟨k13t3c3_w.1, by decide +kernel⟩
theorem k13t3c4 : chk [] rt 0 13 3 0x200 0 = false := k13t3c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c5_w : { _u : Unit // chk [] rt 0 13 3 0x800 0 = false } := ⟨k13t3c4_w.1, by decide +kernel⟩
theorem k13t3c5 : chk [] rt 0 13 3 0x800 0 = false := k13t3c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c6_w : { _u : Unit // chk [] rt 0 13 3 0x1000 0 = false } := ⟨k13t3c5_w.1, by decide +kernel⟩
theorem k13t3c6 : chk [] rt 0 13 3 0x1000 0 = false := k13t3c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c7_w : { _u : Unit // chk [] rt 0 13 3 0x2000 0 = false } := ⟨k13t3c6_w.1, by decide +kernel⟩
theorem k13t3c7 : chk [] rt 0 13 3 0x2000 0 = false := k13t3c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c8_w : { _u : Unit // chk [] rt 0 13 3 0x20000 0 = false } := ⟨k13t3c7_w.1, by decide +kernel⟩
theorem k13t3c8 : chk [] rt 0 13 3 0x20000 0 = false := k13t3c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c9_w : { _u : Unit // chk [] rt 0 13 3 0x40000 0 = false } := ⟨k13t3c8_w.1, by decide +kernel⟩
theorem k13t3c9 : chk [] rt 0 13 3 0x40000 0 = false := k13t3c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c10_w : { _u : Unit // chk [] rt 0 13 3 0x80000 0 = false } := ⟨k13t3c9_w.1, by decide +kernel⟩
theorem k13t3c10 : chk [] rt 0 13 3 0x80000 0 = false := k13t3c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c11_w : { _u : Unit // chk [] rt 0 13 3 0x1000000 0 = false } := ⟨k13t3c10_w.1, by decide +kernel⟩
theorem k13t3c11 : chk [] rt 0 13 3 0x1000000 0 = false := k13t3c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c12_w : { _u : Unit // chk [] rt 0 13 3 0x2000000 0 = false } := ⟨k13t3c11_w.1, by decide +kernel⟩
theorem k13t3c12 : chk [] rt 0 13 3 0x2000000 0 = false := k13t3c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c13_w : { _u : Unit // chk [] rt 0 13 3 0x4000000 0 = false } := ⟨k13t3c12_w.1, by decide +kernel⟩
theorem k13t3c13 : chk [] rt 0 13 3 0x4000000 0 = false := k13t3c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c14_w : { _u : Unit // chk [] rt 0 13 3 0x20000000 0 = false } := ⟨k13t3c13_w.1, by decide +kernel⟩
theorem k13t3c14 : chk [] rt 0 13 3 0x20000000 0 = false := k13t3c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c15_w : { _u : Unit // chk [] rt 0 13 3 0x1d8f1c5f0 0 = false } := ⟨k13t3c14_w.1, by decide +kernel⟩
theorem k13t3c15 : chk [] rt 0 13 3 0x1d8f1c5f0 0 = false := k13t3c15_w.2
noncomputable section unaryCertificates3
def j1118 : Cert (U 3 0) := ⟨k13t3c15_w.1, by decide +kernel⟩
def j1119 : Cert (U 3 1) := ⟨j1118.1, by decide +kernel⟩
def j1120 : Cert (U 3 2) := ⟨j1119.1, by decide +kernel⟩
def j1121 : Cert (U 3 3) := ⟨j1120.1, by decide +kernel⟩
def j1122 : Cert (U 3 4) := ⟨j1121.1, by decide +kernel⟩
def j1123 : Cert (U 3 5) := ⟨j1122.1, by decide +kernel⟩
def j1124 : Cert (U 3 6) := ⟨j1123.1, by decide +kernel⟩
def j1125 : Cert (U 3 7) := ⟨j1124.1, by decide +kernel⟩
def j1126 : Cert (U 3 8) := ⟨j1125.1, by decide +kernel⟩
def j1127 : Cert (U 3 9) := ⟨j1126.1, by decide +kernel⟩
def j1128 : Cert (U 3 10) := ⟨j1127.1, by decide +kernel⟩
def j1129 : Cert (U 3 11) := ⟨j1128.1, by decide +kernel⟩
def j1130 : Cert (U 3 12) := ⟨j1129.1, by decide +kernel⟩
def j1131 : Cert (U 3 13) := ⟨j1130.1, by decide +kernel⟩
def j1132 : Cert (U 3 14) := ⟨j1131.1, by decide +kernel⟩
def j1133 : Cert (U 3 15) := ⟨j1132.1, by decide +kernel⟩
def j1134 : Cert (U 3 16) := ⟨j1133.1, by decide +kernel⟩
def j1135 : Cert (U 3 17) := ⟨j1134.1, by decide +kernel⟩
def j1136 : Cert (U 3 18) := ⟨j1135.1, by decide +kernel⟩
def j1137 : Cert (U 3 19) := ⟨j1136.1, by decide +kernel⟩
def j1138 : Cert (U 3 20) := ⟨j1137.1, by decide +kernel⟩
def j1139 : Cert (U 3 21) := ⟨j1138.1, by decide +kernel⟩
def j1140 : Cert (U 3 22) := ⟨j1139.1, by decide +kernel⟩
def j1141 : Cert (U 3 23) := ⟨j1140.1, by decide +kernel⟩
def j1142 : Cert (U 3 24) := ⟨j1141.1, by decide +kernel⟩
def j1143 : Cert (U 3 25) := ⟨j1142.1, by decide +kernel⟩
def j1144 : Cert (U 3 26) := ⟨j1143.1, by decide +kernel⟩
def j1145 : Cert (U 3 27) := ⟨j1144.1, by decide +kernel⟩
def j1146 : Cert (U 3 28) := ⟨j1145.1, by decide +kernel⟩
def j1147 : Cert (U 3 29) := ⟨j1146.1, by decide +kernel⟩
def j1148 : Cert (U 3 30) := ⟨j1147.1, by decide +kernel⟩
def j1149 : Cert (U 3 31) := ⟨j1148.1, by decide +kernel⟩
end unaryCertificates3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t3c16_w : { _u : Unit // chk [] rt 0 13 3 0x0 1 = false } := ⟨j1149.1, by rw [←ExactUnarySplit.sliceCheck_all, uRoot3]; unfold unaryContinuation; rw [ExactUnarySplit.sliceMove_all]; exact joinU 3 j1118.2 j1119.2 j1120.2 j1121.2 j1122.2 j1123.2 j1124.2 j1125.2 j1126.2 j1127.2 j1128.2 j1129.2 j1130.2 j1131.2 j1132.2 j1133.2 j1134.2 j1135.2 j1136.2 j1137.2 j1138.2 j1139.2 j1140.2 j1141.2 j1142.2 j1143.2 j1144.2 j1145.2 j1146.2 j1147.2 j1148.2 j1149.2⟩
theorem k13t3c16 : chk [] rt 0 13 3 0x0 1 = false := k13t3c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t3full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k13t3 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 3 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k13t3full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k13t3c0
  · subst p; exact k13t3c1
  · subst p; exact k13t3c2
  · subst p; exact k13t3c3
  · subst p; exact k13t3c4
  · subst p; exact k13t3c5
  · subst p; exact k13t3c6
  · subst p; exact k13t3c7
  · subst p; exact k13t3c8
  · subst p; exact k13t3c9
  · subst p; exact k13t3c10
  · subst p; exact k13t3c11
  · subst p; exact k13t3c12
  · subst p; exact k13t3c13
  · subst p; exact k13t3c14
  · subst p; exact k13t3c15
  · subst p; exact k13t3c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c0_w : { _u : Unit // chk [] rt 0 13 4 0x1 0 = false } := ⟨k13t3c16_w.1, by decide +kernel⟩
theorem k13t4c0 : chk [] rt 0 13 4 0x1 0 = false := k13t4c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c1_w : { _u : Unit // chk [] rt 0 13 4 0x2 0 = false } := ⟨k13t4c0_w.1, by decide +kernel⟩
theorem k13t4c1 : chk [] rt 0 13 4 0x2 0 = false := k13t4c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c2_w : { _u : Unit // chk [] rt 0 13 4 0x4 0 = false } := ⟨k13t4c1_w.1, by decide +kernel⟩
theorem k13t4c2 : chk [] rt 0 13 4 0x4 0 = false := k13t4c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c3_w : { _u : Unit // chk [] rt 0 13 4 0x8 0 = false } := ⟨k13t4c2_w.1, by decide +kernel⟩
theorem k13t4c3 : chk [] rt 0 13 4 0x8 0 = false := k13t4c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c4_w : { _u : Unit // chk [] rt 0 13 4 0x200 0 = false } := ⟨k13t4c3_w.1, by decide +kernel⟩
theorem k13t4c4 : chk [] rt 0 13 4 0x200 0 = false := k13t4c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c5_w : { _u : Unit // chk [] rt 0 13 4 0x800 0 = false } := ⟨k13t4c4_w.1, by decide +kernel⟩
theorem k13t4c5 : chk [] rt 0 13 4 0x800 0 = false := k13t4c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c6_w : { _u : Unit // chk [] rt 0 13 4 0x1000 0 = false } := ⟨k13t4c5_w.1, by decide +kernel⟩
theorem k13t4c6 : chk [] rt 0 13 4 0x1000 0 = false := k13t4c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c7_w : { _u : Unit // chk [] rt 0 13 4 0x2000 0 = false } := ⟨k13t4c6_w.1, by decide +kernel⟩
theorem k13t4c7 : chk [] rt 0 13 4 0x2000 0 = false := k13t4c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c8_w : { _u : Unit // chk [] rt 0 13 4 0x20000 0 = false } := ⟨k13t4c7_w.1, by decide +kernel⟩
theorem k13t4c8 : chk [] rt 0 13 4 0x20000 0 = false := k13t4c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c9_w : { _u : Unit // chk [] rt 0 13 4 0x40000 0 = false } := ⟨k13t4c8_w.1, by decide +kernel⟩
theorem k13t4c9 : chk [] rt 0 13 4 0x40000 0 = false := k13t4c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c10_w : { _u : Unit // chk [] rt 0 13 4 0x80000 0 = false } := ⟨k13t4c9_w.1, by decide +kernel⟩
theorem k13t4c10 : chk [] rt 0 13 4 0x80000 0 = false := k13t4c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c11_w : { _u : Unit // chk [] rt 0 13 4 0x1000000 0 = false } := ⟨k13t4c10_w.1, by decide +kernel⟩
theorem k13t4c11 : chk [] rt 0 13 4 0x1000000 0 = false := k13t4c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c12_w : { _u : Unit // chk [] rt 0 13 4 0x2000000 0 = false } := ⟨k13t4c11_w.1, by decide +kernel⟩
theorem k13t4c12 : chk [] rt 0 13 4 0x2000000 0 = false := k13t4c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c13_w : { _u : Unit // chk [] rt 0 13 4 0x4000000 0 = false } := ⟨k13t4c12_w.1, by decide +kernel⟩
theorem k13t4c13 : chk [] rt 0 13 4 0x4000000 0 = false := k13t4c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c14_w : { _u : Unit // chk [] rt 0 13 4 0x20000000 0 = false } := ⟨k13t4c13_w.1, by decide +kernel⟩
theorem k13t4c14 : chk [] rt 0 13 4 0x20000000 0 = false := k13t4c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c15_w : { _u : Unit // chk [] rt 0 13 4 0x1d8f1c5f0 0 = false } := ⟨k13t4c14_w.1, by decide +kernel⟩
theorem k13t4c15 : chk [] rt 0 13 4 0x1d8f1c5f0 0 = false := k13t4c15_w.2
noncomputable section unaryCertificates4
def j1150 : Cert (U 4 0) := ⟨k13t4c15_w.1, by decide +kernel⟩
def j1151 : Cert (U 4 1) := ⟨j1150.1, by decide +kernel⟩
def j1152 : Cert (U 4 2) := ⟨j1151.1, by decide +kernel⟩
def j1153 : Cert (U 4 3) := ⟨j1152.1, by decide +kernel⟩
def j1154 : Cert (U 4 4) := ⟨j1153.1, by decide +kernel⟩
def j1155 : Cert (U 4 5) := ⟨j1154.1, by decide +kernel⟩
def j1156 : Cert (U 4 6) := ⟨j1155.1, by decide +kernel⟩
def j1157 : Cert (U 4 7) := ⟨j1156.1, by decide +kernel⟩
def j1158 : Cert (U 4 8) := ⟨j1157.1, by decide +kernel⟩
def j1159 : Cert (U 4 9) := ⟨j1158.1, by decide +kernel⟩
def j1160 : Cert (U 4 10) := ⟨j1159.1, by decide +kernel⟩
def j1161 : Cert (U 4 11) := ⟨j1160.1, by decide +kernel⟩
def j1162 : Cert (U 4 12) := ⟨j1161.1, by decide +kernel⟩
def j1163 : Cert (U 4 13) := ⟨j1162.1, by decide +kernel⟩
def j1164 : Cert (U 4 14) := ⟨j1163.1, by decide +kernel⟩
def j1165 : Cert (U 4 15) := ⟨j1164.1, by decide +kernel⟩
def j1166 : Cert (U 4 16) := ⟨j1165.1, by decide +kernel⟩
def j1167 : Cert (U 4 17) := ⟨j1166.1, by decide +kernel⟩
def j1168 : Cert (U 4 18) := ⟨j1167.1, by decide +kernel⟩
def j1169 : Cert (U 4 19) := ⟨j1168.1, by decide +kernel⟩
def j1170 : Cert (U 4 20) := ⟨j1169.1, by decide +kernel⟩
def j1171 : Cert (U 4 21) := ⟨j1170.1, by decide +kernel⟩
def j1172 : Cert (U 4 22) := ⟨j1171.1, by decide +kernel⟩
def j1173 : Cert (U 4 23) := ⟨j1172.1, by decide +kernel⟩
def j1174 : Cert (U 4 24) := ⟨j1173.1, by decide +kernel⟩
def j1175 : Cert (U 4 25) := ⟨j1174.1, by decide +kernel⟩
def j1176 : Cert (U 4 26) := ⟨j1175.1, by decide +kernel⟩
def j1177 : Cert (U 4 27) := ⟨j1176.1, by decide +kernel⟩
def j1178 : Cert (U 4 28) := ⟨j1177.1, by decide +kernel⟩
def j1179 : Cert (U 4 29) := ⟨j1178.1, by decide +kernel⟩
def j1180 : Cert (U 4 30) := ⟨j1179.1, by decide +kernel⟩
def j1181 : Cert (U 4 31) := ⟨j1180.1, by decide +kernel⟩
end unaryCertificates4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t4c16_w : { _u : Unit // chk [] rt 0 13 4 0x0 1 = false } := ⟨j1181.1, by rw [←ExactUnarySplit.sliceCheck_all, uRoot4]; unfold unaryContinuation; rw [ExactUnarySplit.sliceMove_all]; exact joinU 4 j1150.2 j1151.2 j1152.2 j1153.2 j1154.2 j1155.2 j1156.2 j1157.2 j1158.2 j1159.2 j1160.2 j1161.2 j1162.2 j1163.2 j1164.2 j1165.2 j1166.2 j1167.2 j1168.2 j1169.2 j1170.2 j1171.2 j1172.2 j1173.2 j1174.2 j1175.2 j1176.2 j1177.2 j1178.2 j1179.2 j1180.2 j1181.2⟩
theorem k13t4c16 : chk [] rt 0 13 4 0x0 1 = false := k13t4c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t4full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k13t4 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 4 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k13t4full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k13t4c0
  · subst p; exact k13t4c1
  · subst p; exact k13t4c2
  · subst p; exact k13t4c3
  · subst p; exact k13t4c4
  · subst p; exact k13t4c5
  · subst p; exact k13t4c6
  · subst p; exact k13t4c7
  · subst p; exact k13t4c8
  · subst p; exact k13t4c9
  · subst p; exact k13t4c10
  · subst p; exact k13t4c11
  · subst p; exact k13t4c12
  · subst p; exact k13t4c13
  · subst p; exact k13t4c14
  · subst p; exact k13t4c15
  · subst p; exact k13t4c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c0_w : { _u : Unit // chk [] rt 0 13 5 0x1 0 = false } := ⟨k13t4c16_w.1, by decide +kernel⟩
theorem k13t5c0 : chk [] rt 0 13 5 0x1 0 = false := k13t5c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c1_w : { _u : Unit // chk [] rt 0 13 5 0x2 0 = false } := ⟨k13t5c0_w.1, by decide +kernel⟩
theorem k13t5c1 : chk [] rt 0 13 5 0x2 0 = false := k13t5c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c2_w : { _u : Unit // chk [] rt 0 13 5 0x4 0 = false } := ⟨k13t5c1_w.1, by decide +kernel⟩
theorem k13t5c2 : chk [] rt 0 13 5 0x4 0 = false := k13t5c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c3_w : { _u : Unit // chk [] rt 0 13 5 0x8 0 = false } := ⟨k13t5c2_w.1, by decide +kernel⟩
theorem k13t5c3 : chk [] rt 0 13 5 0x8 0 = false := k13t5c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c4_w : { _u : Unit // chk [] rt 0 13 5 0x200 0 = false } := ⟨k13t5c3_w.1, by decide +kernel⟩
theorem k13t5c4 : chk [] rt 0 13 5 0x200 0 = false := k13t5c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c5_w : { _u : Unit // chk [] rt 0 13 5 0x800 0 = false } := ⟨k13t5c4_w.1, by decide +kernel⟩
theorem k13t5c5 : chk [] rt 0 13 5 0x800 0 = false := k13t5c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c6_w : { _u : Unit // chk [] rt 0 13 5 0x1000 0 = false } := ⟨k13t5c5_w.1, by decide +kernel⟩
theorem k13t5c6 : chk [] rt 0 13 5 0x1000 0 = false := k13t5c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c7_w : { _u : Unit // chk [] rt 0 13 5 0x2000 0 = false } := ⟨k13t5c6_w.1, by decide +kernel⟩
theorem k13t5c7 : chk [] rt 0 13 5 0x2000 0 = false := k13t5c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c8_w : { _u : Unit // chk [] rt 0 13 5 0x20000 0 = false } := ⟨k13t5c7_w.1, by decide +kernel⟩
theorem k13t5c8 : chk [] rt 0 13 5 0x20000 0 = false := k13t5c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c9_w : { _u : Unit // chk [] rt 0 13 5 0x40000 0 = false } := ⟨k13t5c8_w.1, by decide +kernel⟩
theorem k13t5c9 : chk [] rt 0 13 5 0x40000 0 = false := k13t5c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c10_w : { _u : Unit // chk [] rt 0 13 5 0x80000 0 = false } := ⟨k13t5c9_w.1, by decide +kernel⟩
theorem k13t5c10 : chk [] rt 0 13 5 0x80000 0 = false := k13t5c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c11_w : { _u : Unit // chk [] rt 0 13 5 0x1000000 0 = false } := ⟨k13t5c10_w.1, by decide +kernel⟩
theorem k13t5c11 : chk [] rt 0 13 5 0x1000000 0 = false := k13t5c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c12_w : { _u : Unit // chk [] rt 0 13 5 0x2000000 0 = false } := ⟨k13t5c11_w.1, by decide +kernel⟩
theorem k13t5c12 : chk [] rt 0 13 5 0x2000000 0 = false := k13t5c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c13_w : { _u : Unit // chk [] rt 0 13 5 0x4000000 0 = false } := ⟨k13t5c12_w.1, by decide +kernel⟩
theorem k13t5c13 : chk [] rt 0 13 5 0x4000000 0 = false := k13t5c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c14_w : { _u : Unit // chk [] rt 0 13 5 0x20000000 0 = false } := ⟨k13t5c13_w.1, by decide +kernel⟩
theorem k13t5c14 : chk [] rt 0 13 5 0x20000000 0 = false := k13t5c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c15_w : { _u : Unit // chk [] rt 0 13 5 0x1d8f1c5f0 0 = false } := ⟨k13t5c14_w.1, by decide +kernel⟩
theorem k13t5c15 : chk [] rt 0 13 5 0x1d8f1c5f0 0 = false := k13t5c15_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t5c16_w : { _u : Unit // chk [] rt 0 13 5 0x0 1 = false } := ⟨k13t5c15_w.1, by decide +kernel⟩
theorem k13t5c16 : chk [] rt 0 13 5 0x0 1 = false := k13t5c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t5full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k13t5 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 5 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k13t5full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k13t5c0
  · subst p; exact k13t5c1
  · subst p; exact k13t5c2
  · subst p; exact k13t5c3
  · subst p; exact k13t5c4
  · subst p; exact k13t5c5
  · subst p; exact k13t5c6
  · subst p; exact k13t5c7
  · subst p; exact k13t5c8
  · subst p; exact k13t5c9
  · subst p; exact k13t5c10
  · subst p; exact k13t5c11
  · subst p; exact k13t5c12
  · subst p; exact k13t5c13
  · subst p; exact k13t5c14
  · subst p; exact k13t5c15
  · subst p; exact k13t5c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c0_w : { _u : Unit // chk [] rt 0 13 6 0x1 0 = false } := ⟨k13t5c16_w.1, by decide +kernel⟩
theorem k13t6c0 : chk [] rt 0 13 6 0x1 0 = false := k13t6c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c1_w : { _u : Unit // chk [] rt 0 13 6 0x2 0 = false } := ⟨k13t6c0_w.1, by decide +kernel⟩
theorem k13t6c1 : chk [] rt 0 13 6 0x2 0 = false := k13t6c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c2_w : { _u : Unit // chk [] rt 0 13 6 0x4 0 = false } := ⟨k13t6c1_w.1, by decide +kernel⟩
theorem k13t6c2 : chk [] rt 0 13 6 0x4 0 = false := k13t6c2_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c3_w : { _u : Unit // chk [] rt 0 13 6 0x8 0 = false } := ⟨k13t6c2_w.1, by decide +kernel⟩
theorem k13t6c3 : chk [] rt 0 13 6 0x8 0 = false := k13t6c3_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c4_w : { _u : Unit // chk [] rt 0 13 6 0x200 0 = false } := ⟨k13t6c3_w.1, by decide +kernel⟩
theorem k13t6c4 : chk [] rt 0 13 6 0x200 0 = false := k13t6c4_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c5_w : { _u : Unit // chk [] rt 0 13 6 0x800 0 = false } := ⟨k13t6c4_w.1, by decide +kernel⟩
theorem k13t6c5 : chk [] rt 0 13 6 0x800 0 = false := k13t6c5_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c6_w : { _u : Unit // chk [] rt 0 13 6 0x1000 0 = false } := ⟨k13t6c5_w.1, by decide +kernel⟩
theorem k13t6c6 : chk [] rt 0 13 6 0x1000 0 = false := k13t6c6_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c7_w : { _u : Unit // chk [] rt 0 13 6 0x2000 0 = false } := ⟨k13t6c6_w.1, by decide +kernel⟩
theorem k13t6c7 : chk [] rt 0 13 6 0x2000 0 = false := k13t6c7_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c8_w : { _u : Unit // chk [] rt 0 13 6 0x20000 0 = false } := ⟨k13t6c7_w.1, by decide +kernel⟩
theorem k13t6c8 : chk [] rt 0 13 6 0x20000 0 = false := k13t6c8_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c9_w : { _u : Unit // chk [] rt 0 13 6 0x40000 0 = false } := ⟨k13t6c8_w.1, by decide +kernel⟩
theorem k13t6c9 : chk [] rt 0 13 6 0x40000 0 = false := k13t6c9_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c10_w : { _u : Unit // chk [] rt 0 13 6 0x80000 0 = false } := ⟨k13t6c9_w.1, by decide +kernel⟩
theorem k13t6c10 : chk [] rt 0 13 6 0x80000 0 = false := k13t6c10_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c11_w : { _u : Unit // chk [] rt 0 13 6 0x1000000 0 = false } := ⟨k13t6c10_w.1, by decide +kernel⟩
theorem k13t6c11 : chk [] rt 0 13 6 0x1000000 0 = false := k13t6c11_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c12_w : { _u : Unit // chk [] rt 0 13 6 0x2000000 0 = false } := ⟨k13t6c11_w.1, by decide +kernel⟩
theorem k13t6c12 : chk [] rt 0 13 6 0x2000000 0 = false := k13t6c12_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c13_w : { _u : Unit // chk [] rt 0 13 6 0x4000000 0 = false } := ⟨k13t6c12_w.1, by decide +kernel⟩
theorem k13t6c13 : chk [] rt 0 13 6 0x4000000 0 = false := k13t6c13_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c14_w : { _u : Unit // chk [] rt 0 13 6 0x20000000 0 = false } := ⟨k13t6c13_w.1, by decide +kernel⟩
theorem k13t6c14 : chk [] rt 0 13 6 0x20000000 0 = false := k13t6c14_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c15_w : { _u : Unit // chk [] rt 0 13 6 0x1d8f1c5f0 0 = false } := ⟨k13t6c14_w.1, by decide +kernel⟩
theorem k13t6c15 : chk [] rt 0 13 6 0x1d8f1c5f0 0 = false := k13t6c15_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t6c16_w : { _u : Unit // chk [] rt 0 13 6 0x0 1 = false } := ⟨k13t6c15_w.1, by decide +kernel⟩
theorem k13t6c16 : chk [] rt 0 13 6 0x0 1 = false := k13t6c16_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t6full : mFull [(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)] = true := by decide +kernel
lemma k13t6 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 6 p.1 p.2 = false := by
  refine ⟨[(0x1, 0), (0x2, 0), (0x4, 0), (0x8, 0), (0x200, 0), (0x800, 0), (0x1000, 0), (0x2000, 0), (0x20000, 0), (0x40000, 0), (0x80000, 0), (0x1000000, 0), (0x2000000, 0), (0x4000000, 0), (0x20000000, 0), (0x1d8f1c5f0, 0), (0x0, 1)], k13t6full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact k13t6c0
  · subst p; exact k13t6c1
  · subst p; exact k13t6c2
  · subst p; exact k13t6c3
  · subst p; exact k13t6c4
  · subst p; exact k13t6c5
  · subst p; exact k13t6c6
  · subst p; exact k13t6c7
  · subst p; exact k13t6c8
  · subst p; exact k13t6c9
  · subst p; exact k13t6c10
  · subst p; exact k13t6c11
  · subst p; exact k13t6c12
  · subst p; exact k13t6c13
  · subst p; exact k13t6c14
  · subst p; exact k13t6c15
  · subst p; exact k13t6c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t7c0_w : { _u : Unit // chk [] rt 0 13 7 0x1ffffffff 0 = false } := ⟨k13t6c16_w.1, by decide +kernel⟩
theorem k13t7c0 : chk [] rt 0 13 7 0x1ffffffff 0 = false := k13t7c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t7c1_w : { _u : Unit // chk [] rt 0 13 7 0x0 1 = false } := ⟨k13t7c0_w.1, by decide +kernel⟩
theorem k13t7c1 : chk [] rt 0 13 7 0x0 1 = false := k13t7c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t7full : mFull [(0x1ffffffff, 0), (0x0, 1)] = true := by decide +kernel
lemma k13t7 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 7 p.1 p.2 = false := by
  refine ⟨[(0x1ffffffff, 0), (0x0, 1)], k13t7full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · subst p; exact k13t7c0
  · subst p; exact k13t7c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t8c0_w : { _u : Unit // chk [] rt 0 13 8 0x1ffffffff 0 = false } := ⟨k13t7c1_w.1, by decide +kernel⟩
theorem k13t8c0 : chk [] rt 0 13 8 0x1ffffffff 0 = false := k13t8c0_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t8c1_w : { _u : Unit // chk [] rt 0 13 8 0x0 1 = false } := ⟨k13t8c0_w.1, by decide +kernel⟩
theorem k13t8c1 : chk [] rt 0 13 8 0x0 1 = false := k13t8c1_w.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13t8full : mFull [(0x1ffffffff, 0), (0x0, 1)] = true := by decide +kernel
lemma k13t8 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 8 p.1 p.2 = false := by
  refine ⟨[(0x1ffffffff, 0), (0x0, 1)], k13t8full, fun p hp => ?_⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · subst p; exact k13t8c0
  · subst p; exact k13t8c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t9ok_w : { _u : Unit // chk [] rt 0 13 9 FF 1 = false } := ⟨k13t8c1_w.1, by decide +kernel⟩
theorem k13t9ok : chk [] rt 0 13 9 FF 1 = false := k13t9ok_w.2
lemma k13t9 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 9 p.1 p.2 = false := one k13t9ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t10ok_w : { _u : Unit // chk [] rt 0 13 10 FF 1 = false } := ⟨k13t9ok_w.1, by decide +kernel⟩
theorem k13t10ok : chk [] rt 0 13 10 FF 1 = false := k13t10ok_w.2
lemma k13t10 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 10 p.1 p.2 = false := one k13t10ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t11ok_w : { _u : Unit // chk [] rt 0 13 11 FF 1 = false } := ⟨k13t10ok_w.1, by decide +kernel⟩
theorem k13t11ok : chk [] rt 0 13 11 FF 1 = false := k13t11ok_w.2
lemma k13t11 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 11 p.1 p.2 = false := one k13t11ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t12ok_w : { _u : Unit // chk [] rt 0 13 12 FF 1 = false } := ⟨k13t11ok_w.1, by decide +kernel⟩
theorem k13t12ok : chk [] rt 0 13 12 FF 1 = false := k13t12ok_w.2
lemma k13t12 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 12 p.1 p.2 = false := one k13t12ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def k13t13ok_w : { _u : Unit // chk [] rt 0 13 13 FF 1 = false } := ⟨k13t12ok_w.1, by decide +kernel⟩
theorem k13t13ok : chk [] rt 0 13 13 FF 1 = false := k13t13ok_w.2
lemma k13t13 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 13 13 p.1 p.2 = false := one k13t13ok
lemma iroot : Imp [] 0 13 := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by
  interval_cases t
  · exact k12t0
  · exact k12t1
  · exact k12t2
  · exact k12t3
  · exact k12t4
  · exact k12t5
  · exact k12t6
  · exact k12t7
  · exact k12t8
  · exact k12t9
  · exact k12t10
  · exact k12t11
  · exact k12t12)
lemma iroot_pos {t : ℕ} {S : Finset ℕ} (ht1 : 1 ≤ t) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))
    (hl : Live Z0 (mz 0) (tz 0) 13 t S) : False := by
  have hmin : ∀ q < 13, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := fun q hq => iroot q hq
  have hm0 : Min Z0 (mz 0) (tz 0) 13 t S := ⟨hl, fun q hq hs => hmin q hq (hs.mono le_rfl (by rintro x (hx | hx); exact hS hx; exact Or.inr hx))⟩
  have htk : t < 14 := by have := hm0.size.2; omega
  apply imp_of_live (L := 14) (Or.inl rfl) root_p (by norm_num) ir (by omega) hS hl hmin
  right
  interval_cases t
  · exact k13t1
  · exact k13t2
  · exact k13t3
  · exact k13t4
  · exact k13t5
  · exact k13t6
  · exact k13t7
  · exact k13t8
  · exact k13t9
  · exact k13t10
  · exact k13t11
  · exact k13t12
  · exact k13t13
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 6 → Bool) : Bool := ((x 0 && x 1 && x 3) || (x 0 && x 2 && x 3) || (x 1 && x 2 && x 3) || (x 1 && x 2 && x 4) || (x 0 && x 3 && x 4) || (x 1 && x 3 && x 4) || (x 1 && x 2 && x 5) || (x 0 && x 3 && x 5) || (x 0 && x 4 && x 5) || (x 2 && x 3 && x 4 && x 5))
def EF : ℕ := ((rawP.getD 0 0 &&& rawP.getD 1 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 2 0 &&& rawP.getD 3 0) ||| (rawP.getD 1 0 &&& rawP.getD 2 0 &&& rawP.getD 3 0) ||| (rawP.getD 1 0 &&& rawP.getD 2 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 3 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 3 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 2 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 3 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 4 0 &&& rawP.getD 5 0) ||| (rawP.getD 2 0 &&& rawP.getD 3 0 &&& rawP.getD 4 0 &&& rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 6 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 6 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 6 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
lemma ex_sol_not {T : ℕ} (m : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
    (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ g ∈ gs, g.op = GateOp.not) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    Sol Z0 m T (gs.length - 1) S ∨ ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T gs.length t S0 := by
  induction gs with
  | nil => intro _ _ _ _ _ _ hnot; simp at hnot
  | cons g gs ih =>
    intro w S hw h0 hm hg hnot hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have hwm_stay : gv m w g ∈ S → ∀ x ∈ w ++ [gv m w g], x ∈ S := fun h x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hw x hx; exact h
    have hwm_ins : ∀ x ∈ w ++ [gv m w g], x ∈ insert (gv m w g) S := fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact Or.inr (hw x hx); exact Or.inl rfl
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.and, i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact Or.inl ((Sol.bi (d := false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op false (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact Or.inl (hl1.sol.mono le_rfl hsub)
            · refine Or.inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact Or.inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · have hnot' : ∃ g' ∈ gs, g'.op = GateOp.not := by
        rcases hnot with ⟨g', hg', ho⟩; simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'; simp at ho; exact ⟨g', hg', ho⟩
      match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, []⟩]) S (hwm_stay h0) h0 hm hgs hT)
      | [i] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or, [i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
      | i :: j :: _ =>
        rcases ih (w ++ [gv m w ⟨.or, i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t, ht, S1, hS1, hl1⟩
        · exact Or.inl ((Sol.bi (d := true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs <;> simp at hnot' ⊢) subset_rfl)
        · by_cases hz : op true (w.getD i 0) (w.getD j 0) ∈ S1
          · by_cases hab : w.getD i 0 = w.getD j 0
            · have hsub : (S1 : Set ℕ) ⊆ S := fun x hx => (hS1 hx).elim (fun e => by subst e; rw [hab, op_self]; exact rd j) id
              exact Or.inl (hl1.sol.mono le_rfl hsub)
            · refine Or.inr ⟨t, ht, insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))), ?_, Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl | ⟨h1, h2⟩; exact rd i; exact rd j; exact (hS1 h1).resolve_left h2
          · exact Or.inl (hl1.sol.mono le_rfl (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))
    · match l with
      | [] => exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not, []⟩]) S (hwm_stay hm) h0 hm hgs hT)
      | i :: _ =>
        have go := ex_sol m gs (w ++ [gv m w ⟨.not, i :: _⟩]) (insert (w.getD i 0 ^^^ m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
        obtain ⟨k, hk, t, S1, hS1, hl1⟩ := go.live
        by_cases hz : w.getD i 0 ^^^ m ∈ S1
        · have hsub : ((insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m)) : Finset ℕ) : Set ℕ) ⊆ S := by
            intro x hx; simp at hx; rcases hx with rfl | ⟨h1, h2⟩; exact rd i; exact (hS1 h1).resolve_left h2
          have hlu : Live Z0 m T (k + 1) (t + 1) (insert (w.getD i 0) (S1.erase (w.getD i 0 ^^^ m))) := Live.un (by rwa [Finset.insert_erase hz])
          by_cases hkeq : k = gs.length
          · subst hkeq; exact Or.inr ⟨t + 1, by omega, _, hsub, hlu⟩
          · exact Or.inl (hlu.sol.mono (by simp; omega) hsub)
        · exact Or.inl (hl1.sol.mono (by simp; omega) (fun x hx => (hS1 hx).resolve_left (fun e => hz (e ▸ hx))))

theorem bridge_not (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates, o⟩) (hnot : ∃ g ∈ gates, g.op = GateOp.not)
    (hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) (gates.length - 1) (C (mz 0) (WZ [] 0)) ∨
    ∃ t, 1 ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ C (mz 0) (WZ [] 0) ∧ Live Z0 (mz 0) (tz 0) gates.length t S0 := by
  let row : ℕ → Fin 6 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by intro x hx; simp only [init, List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx; exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by intro k hk; simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]; rw [row_list]
  have hout : (ex (mz 0) gates init).getD o 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) o
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1; rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]; rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn (row k))).getD o false = f (row k) at h
      rw [h]; exact (f_bit k).symm
  exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o, hout⟩

section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (4276808384 * 2 ^ 32 + 4005619712) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 6 → Bool, f x = target x := by
  decide +kernel

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [14, 6]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 18]⟩], 19⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem solve (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x := by
  obtain ⟨⟨gates, o⟩, fits, size, computes⟩ := h
  have hsz : Circuit.size ⟨gates, o⟩ = gates.length := rfl
  have hws : witness.size = 14 := rfl
  have hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y := fun y => (computes y).trans (f_target y).symm
  by_cases hnot : ∃ g ∈ gates, g.op = GateOp.not
  · have hge : 14 ≤ gates.length := by
      by_contra hlt
      rcases bridge_not gates o fits hnot hf with hsol | ⟨t, ht1, S0, hS0, hl0⟩
      · exact iroot (gates.length - 1) (by omega) hsol
      · by_cases hlt2 : gates.length < 13
        · exact iroot gates.length hlt2 (hl0.W hS0)
        · have heq : gates.length = 13 := by omega
          rw [heq] at hl0
          exact iroot_pos ht1 hS0 hl0
    exact ⟨witness, witness_mono, by omega, witness_eval⟩
  · refine ⟨⟨gates, o⟩, fun g hg => ?_, size, computes⟩
    obtain ⟨ho, hl⟩ := fits g hg
    change g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not at ho
    have hmono : g.op = GateOp.and ∨ g.op = GateOp.or := by
      rcases ho with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hnot ⟨g, hg, h⟩).elim
    exact ⟨hmono, hl⟩

end sixin
end PEqualNP.Outside.L_meta_48553

theorem PEqualNP.Outside.L_meta_48553 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808384 * 2 ^ 32 + 4005619712) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808384 * 2 ^ 32 + 4005619712) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_48553.solve
