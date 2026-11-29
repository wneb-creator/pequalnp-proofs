import Mathlib.Data.BitVec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import PEqualNP.Defs

-- The live-wire search, checker and input-fixing lift are copied from the merged L_meta_40411,
-- which copies L_meta_10856 (same repository, Apache-2.0), which follows L_meta_8453 and L_meta_1667.
-- New here: the search tables for this six-input function, the lift and the AND/OR circuit.

namespace PEqualNP.Outside.L_meta_48825.Model
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 512
def zero : Sig := 0
def one : Sig := BitVec.allOnes 512
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 512) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
theorem getRep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (getRep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (getRep w i) (getRep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (getRep w i)

-- Remove a last computed signal from a backward derivation. A gate whose value
-- is already available, or is unused by the suffix, needs no entry in the plan.
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extractPlan {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

theorem bRead (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [bRead]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

theorem exeBits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega


abbrev Row := Fin 512
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)


theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def inputs : List Sig := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000]
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega



def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

abbrev Choice := Nat × Sig × Sig
def choiceVal (c : Choice) := bin c.1 c.2.1 c.2.2
def allowedB (u : Bool) (d : Nat) := decide (d<2) || (u && decide (d<4))
theorem allowedB_ok {u d} (h : allowedB u d=true) : allowed u d := by
  simpa [allowedB,allowed] using h
def choiceOK (u : Bool) (d : Sig) (pool : List Sig) (c : Choice) :=
  allowedB u c.1 && (availableB u d pool c.2.1 && availableB u d pool c.2.2)

theorem pay_choice {u} {f : Row → Row} {d : Sig} {roots bank pool q}
    (dom : ∀ r, bit (f r) d = true) (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (c : Choice) (valid : choiceOK u d pool c = true) :
    ∃ next, Reach u roots (q+1) next ∧ poolSupply u f next (choiceVal c :: pool) := by
  simp only [choiceOK,Bool.and_eq_true] at valid
  obtain ⟨op,x,y,e,hx,hy,_,_⟩ := comb_prime (allowedB_ok valid.1) (availableB_sound dom hs valid.2.1)
    (availableB_sound dom hs valid.2.2)
  refine ⟨_,Reach.two op hp hx hy,?_⟩
  intro a hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [choiceVal,obs_bin,restrict_comb,e]
    exact Or.inl (by simp)
  · exact available_cons _ (hs _ hm)

def makePool (u : Bool) (d : Sig) (pool : List Sig) : List Choice → Option (List Sig)
  | [] => some pool
  | c::cs => if choiceOK u d pool c then makePool u d (choiceVal c::pool) cs else none

theorem makePool_sound {u} {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    {roots bank q pool} (hp : Reach u roots q bank) (hs : poolSupply u f bank pool)
    (cs : List Choice) {result} (ok : makePool u d pool cs = some result) :
    ∃ next, Reach u roots (q+cs.length) next ∧ poolSupply u f next result := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨_,hp,hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next,hr,sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out,hr',sh'⟩ := ih hr sh ok
      exact ⟨out,by simpa [Nat.add_assoc,Nat.add_comm 1] using hr',sh'⟩
    next => contradiction

def isMaskedConstant (d a : Sig) := masked d a == zero || masked d a == d
theorem count_constants {d : Sig} {f : Row → Row} (dom : ∀ r, bit (f r) d = true)
    (ws : List Sig) : ws.countP (isMaskedConstant d) ≤ mass ((ws.map observe).map (restrictRows f)) := by
  classical
  induction ws with
  | nil => simp [mass]
  | cons a ws ih =>
    simp only [List.countP_cons,List.map_cons,mass_cons]
    cases h : isMaskedConstant d a
    · simpa using (Nat.le_add_left _ _ |> ih.trans)
    · have hc : Constant (restrictRows f (observe a)) := by
        have hh : masked d a = zero ∨ masked d a = d := by simpa only [isMaskedConstant,Bool.or_eq_true,beq_iff_eq] using h
        rcases hh with hz | ho
        · exact ⟨false,masked_zero dom hz⟩
        · exact ⟨true,masked_one dom ho⟩
      simpa [cost,hc,Nat.add_comm] using Nat.succ_le_succ ih

def poolCut (u : Bool) (d : Sig) (L k p : Nat) (pool ws : List Sig) :=
  decide (k+p < L+ws.countP (isMaskedConstant d)) && ws.all (availableB u d pool)

theorem poolCut_sound {u raw T d L} (slice : Slice u raw T d L) (cs : List Choice)
    {pool ws cap} (built : makePool u d raw cs = some pool)
    (nd : ws.Nodup) (cut : poolCut u d L cap cs.length pool ws = true) :
    Impossible u T cap ws.toFinset := by
  intro k hk h
  obtain ⟨f,roots,dom,base,nc,lo⟩ := slice
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) base cs built
  simp only [poolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
  obtain ⟨ineq,all⟩ := cut
  have coveredS : supply u bank ((ws.map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact availableB_sound dom hs (List.all_eq_true.mp all a ha)
  have b := projected_bound f (list_run h ws nd rfl) nc hr coveredS lo
  have massLo := count_constants dom ws
  have hu := ineq
  simp only [Nat.zero_add] at b
  omega



abbrev Move := Sig × Sig × Row
def shifted (d r : Row) : Row :=
  if h : r.val < 512-d.val then ⟨d.val+r.val,by omega⟩ else ⟨r.val-(512-d.val),by omega⟩
def backwards (d : Row) : Row := Fin.ofNat 512 (512-d.val)
def rowMove (m : Move) (r : Row) : Row :=
  if bit r m.1 then shifted m.2.2 r else if bit r m.2.1 then shifted (backwards m.2.2) r else r
def mux (m a b : Sig) := (m &&& a) ||| (~~~m &&& b)
def wordMove (m : Move) (a : Sig) :=
  mux m.1 (a.rotateRight m.2.2.val) (mux m.2.1 (a.rotateRight (backwards m.2.2).val) a)

theorem bit_shift (d r : Row) (a : Sig) : bit r (a.rotateRight d.val) = bit (shifted d r) a := by
  unfold bit
  rw [BitVec.getLsbD_rotateRight_of_lt d.isLt]
  by_cases h : r.val < 512-d.val <;> simp [shifted,h,r.isLt]

theorem bool_mux (p x y : Bool) : (p && x || !p && y) = (if p then x else y) := by cases p <;> simp

theorem bit_mux (r : Row) (m a b : Sig) :
    bit r (mux m a b) = if bit r m then bit r a else bit r b := by
  simp only [bit,mux,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,r.isLt,
    decide_true,Bool.true_and]
  exact bool_mux _ _ _

theorem bit_move (r : Row) (m : Move) (a : Sig) : bit r (wordMove m a) = bit (rowMove m r) a := by
  simp only [wordMove,bit_mux,bit_shift,rowMove]
  cases bit r m.1 <;> cases bit r m.2.1 <;> rfl

def movedRow (ms : List Move) (r : Row) := ms.foldl (fun j m => rowMove m j) r
def movedWord (ms : List Move) (a : Sig) := ms.foldr wordMove a
theorem bit_moved (ms : List Move) (a : Sig) (r : Row) :
    bit r (movedWord ms a) = bit (movedRow ms r) a := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact (bit_move r m _).trans (ih _)
theorem moved_eq_rename (ms : List Move) (a : Sig) : movedWord ms a = rename (movedRow ms) a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact (bit_moved ms a ⟨j,hj⟩).trans (bit_rename _ _ ⟨j,hj⟩).symm

def freeWord (roots : List Sig) (w : Sig) := w==zero || w==one || roots.contains w
theorem freeWord_ok {u roots w} (ok : freeWord roots w = true) :
    Available u (roots.map observe) (observe w) := by
  simp only [freeWord,Bool.or_eq_true,beq_iff_eq,List.contains_eq_mem,decide_eq_true_eq] at ok
  rcases ok with (rfl | rfl) | hm
  · exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
  · exact Or.inr (Or.inl ⟨true,funext bit_one⟩)
  · exact Or.inl (List.mem_map_of_mem hm)

def checkMap (ms : List Move) (raw : List Sig) (T : Sig) (base : List Sig) (G : Sig) :=
  movedWord ms T == G && raw.all (fun a => freeWord base (movedWord ms a))

theorem map_correct {u ms raw T base G} (ok : checkMap ms raw T base G = true) :
    rename (movedRow ms) T = G ∧
    ∀ a ∈ raw, Available u (base.map observe) (observe (rename (movedRow ms) a)) := by
  simp only [checkMap,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,moved_eq_rename] at ok
  exact ⟨ok.1,fun a ha => freeWord_ok (ok.2 a ha)⟩

theorem lower_map {u ms raw T base G L} (ok : checkMap ms raw T base G = true)
    (pT : proper T) (nT : plainWord T=true) (nR : raw.all plainWord=true) (pG : proper G)
    (hL : Lower u base G L) : Lower u raw T L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  simpa using lower_slice pT nT nR pG (movedRow ms) eq supp ∅ (by simp) (by simp) L hL

theorem slice_correct {u ms raw T base G L d} (ok : checkMap ms raw T base G = true)
    (all : movedWord ms d = one) (properG : proper G) (hL : Lower u base G L) :
    Slice u raw T d L := by
  obtain ⟨eq,supp⟩ := map_correct ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G :=
    (observe_rename _ _).symm.trans (congrArg observe eq)
  refine ⟨movedRow ms,base,?_,?_,?_,?_⟩
  · intro r
    rw [←bit_moved,all,bit_one]
  · intro a ha
    rw [←observe_rename]
    exact supp a ha
  · rw [obs]
    exact observe_proper properG
  · rw [obs]
    exact hL

def witnessB (T : Sig) (roots : List Sig) (a : Sig) (rs : Row × Row) :=
  (bit rs.1 T != bit rs.2 T) &&
  roots.all (fun w => w == a || bit rs.1 w == bit rs.2 w)
theorem witnessB_sound {T roots a rs} (ok : witnessB T roots a rs = true) : Essential T roots a := by
  simp only [witnessB,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ⟨rs.1,rs.2,ok.1,fun w hw hne => (ok.2 w hw).resolve_left hne⟩

def checkEssential (T : Sig) (raw : List Sig) (xs : List (Sig × Row × Row)) :=
  plainWord T && raw.all plainWord && xs.all (fun a => witnessB T raw a.1 a.2)
theorem essential_ok {T raw xs} (ok : checkEssential T raw xs = true) :
    ∀ a ∈ (xs.map Prod.fst).toFinset, Essential T raw a := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  intro a ha
  obtain ⟨⟨a,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact witnessB_sound (List.all_eq_true.mp ok.2 _ hm)

theorem essential_plain {T raw xs} (ok : checkEssential T raw xs = true) :
    plainWord T=true ∧ raw.all plainWord=true := by
  simp only [checkEssential,Bool.and_eq_true] at ok
  exact ok.1
theorem lower_count {u raw T} (properT : proper T) (xs : List (Sig × Row × Row))
    (ok : checkEssential T raw xs = true) :
    Lower u raw T ((xs.map Prod.fst).toFinset.card-1) := by
  intro p bank hr hit
  obtain ⟨k,S,hk,run,sub⟩ := reach_live properT (essential_plain ok).1 (essential_plain ok).2 hr hit
  have le : (xs.map Prod.fst).toFinset.card ≤ S.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨r,s,hd,iso⟩ := essential_ok ok a ha
    exact raw_required run raw a sub r s hd iso
  have bound := live_size run
  omega

def checkLift (ms : List Move) (T : Sig) (raw : List Sig) (base : List Sig) (G : Sig)
    (xs : List (Sig × Row × Row)) :=
  checkMap ms raw T base G && checkEssential T raw xs &&
    xs.all (fun a => movedWord ms a.1 == zero || movedWord ms a.1 == one)

theorem lift_ok {u ms T raw base G xs L} (ok : checkLift ms T raw base G xs = true)
    (properT : proper T) (properG : proper G) (low : Lower u base G L) :
    Lower u raw T (L+(xs.map Prod.fst).toFinset.card) := by
  simp only [checkLift,Bool.and_eq_true] at ok
  obtain ⟨eq,supp⟩ := map_correct ok.1.1
  apply lower_slice properT (essential_plain ok.1.2).1 (essential_plain ok.1.2).2 properG _ eq supp _ (essential_ok ok.1.2) _ L low
  intro a ha
  obtain ⟨⟨v,r,s⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  have hh := List.all_eq_true.mp ok.2 _ hm
  simp only [Bool.or_eq_true,beq_iff_eq,moved_eq_rename] at hh
  rcases hh with h | h
  · rw [h]
    exact ⟨false,funext bit_zero⟩
  · rw [h]
    exact ⟨true,funext bit_one⟩



def selected (m : Nat) : List (Nat × Sig) :=
  (List.range 9).filterMap fun i => if m.testBit i then some (i,inputs.getD i zero) else none
def vars (m : Nat) := (selected m).map Prod.snd
def fixRows (z o : Nat) : List Move :=
  (List.range 9).filterMap fun j =>
    let x := inputs.getD j zero
    let step := Fin.ofNat 512 (1 <<< j)
    if z.testBit j then some (zero,x,step)
    else if o.testBit j then some (~~~x,zero,step) else none
def swapRows (v : Nat) : Move :=
  let i := v &&& 15
  let j := v >>> 4
  let a := inputs.getD i zero
  let b := inputs.getD j zero
  let d := (1 <<< j)-(1 <<< i)
  (a &&& ~~~b,b &&& ~~~a,Fin.ofNat 512 d)

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
abbrev BoundPool := Sig × Nat × Nat × List Sig
def BoundPool.domain (c : BoundPool) : Sig := c.1
def BoundPool.bound (c : BoundPool) : Nat := c.2.1
def BoundPool.paid (c : BoundPool) : Nat := c.2.2.1
def BoundPool.wires (c : BoundPool) : List Sig := c.2.2.2

def ValidPool (u : Bool) (raw : List Sig) (T : Sig) (c : BoundPool) :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),
    (∀ r, bit (f r) c.domain = true) ∧ ¬Constant (restrictRows f (observe T)) ∧
    (∀ q ws, Reach u (roots.map observe) q ws → Available u ws (restrictRows f (observe T)) → c.bound ≤ q) ∧
    Reach u (roots.map observe) c.paid bank ∧ poolSupply u f bank c.wires ∧ True

theorem build_valid {u raw T d lb} (h : Slice u raw T d lb) (cs : List Choice) {ws}
    (build : makePool u d raw cs = some ws) : ValidPool u raw T ⟨d,lb,cs.length,ws⟩ := by
  obtain ⟨f,roots,dom,sup,nc,prior⟩ := h
  obtain ⟨bank,hr,hs⟩ := makePool_sound dom (Reach.start (roots:=roots.map observe)) sup cs build
  exact ⟨f,roots,bank,dom,nc,prior,by simpa [BoundPool.paid] using hr,hs,trivial⟩

theorem valid_exclude {u raw T c} (valid : ValidPool u raw T c) (k : Nat) (rest : List Sig)
    (choice : Choice) (paid : Bool)
    (known : ∀ a ∈ rest, availableB u c.domain c.wires a = true)
    (buy : if paid then choiceOK u c.domain c.wires choice = true
       else availableB u c.domain c.wires (choiceVal choice) = true)
    (bound : k+c.paid+paid.toNat <
      c.bound+(choiceVal choice :: rest).countP (isMaskedConstant c.domain))
    (nd : (choiceVal choice :: rest).Nodup) :
    Impossible u T k (choiceVal choice :: rest).toFinset := by
  intro t ht run
  obtain ⟨f,roots,bank,dom,nc,lo,hp,hs,_⟩ := valid
  let ws := choiceVal choice::rest
  have done (n : Nat) (out : List (Wire Row)) (reach : Reach u (roots.map observe) n out)
      (zs : poolSupply u f out (choiceVal choice::rest)) (le : n = c.paid+paid.toNat) : False := by
    have covered : supply u out ((ws.map observe).map (restrictRows f)) := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact zs _ ha
    have b := projected_bound f (list_run run ws nd rfl) nc reach covered lo
    have cm := count_constants dom ws
    change k+c.paid+paid.toNat < c.bound+ws.countP (isMaskedConstant c.domain) at bound
    omega
  cases paid with
  | false =>
    apply done _ _ hp _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact availableB_sound dom hs buy
    · exact availableB_sound dom hs (known _ hm)
  | true =>
    obtain ⟨out,hr,hc⟩ := pay_choice dom hp hs choice buy
    apply done _ _ hr _ rfl
    intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hc _ (by simp)
    · have point : ∀ v ∈ c.wires, Available u out (restrictRows f (observe v)) :=
        fun v hu => hc v (List.mem_cons_of_mem _ hu)
      exact availableB_sound dom point (known _ hm)

def scalarPoolCut (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) :=
  let z := choiceVal op
  let extra := !(availableB u c.domain c.wires z)
  ((k+c.paid+extra.toNat < c.bound+(z::rest).countP (isMaskedConstant c.domain)) &&
    rest.all (availableB u c.domain c.wires)) && (!extra || choiceOK u c.domain c.wires op)

theorem scalarPoolCut_sound {u raw T c} (valid : ValidPool u raw T c) {k rest op}
    (nd : (choiceVal op::rest).Nodup) (cut : scalarPoolCut u c k rest op = true) :
    Impossible u T k (choiceVal op::rest).toFinset := by
  let extra := !(availableB u c.domain c.wires (choiceVal op))
  apply valid_exclude valid k rest op extra _ _ _ nd
  · simp only [scalarPoolCut,Bool.and_eq_true,List.all_eq_true] at cut
    exact cut.1.2
  · simp only [scalarPoolCut,Bool.and_eq_true,Bool.or_eq_true] at cut
    cases he : availableB u c.domain c.wires (choiceVal op) <;> simp_all [extra]
  · simp only [scalarPoolCut,Bool.and_eq_true,decide_eq_true_eq] at cut
    exact cut.1.1

def materialize (u : Bool) (raw : List Sig) (cs : List Choice) (d : Sig) (lb : Nat) : Option BoundPool :=
  (makePool u d raw cs).map (fun pool => ⟨d,lb,cs.length,pool⟩)
theorem materialize_sound {u raw T d L cs c} (slice : Slice u raw T d L)
    (h : materialize u raw cs d L = some c) : ValidPool u raw T c := by
  unfold materialize at h
  cases he : makePool u d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst c
    exact build_valid slice cs he


abbrev Bits := BitVec 152
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 152 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 152 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 152 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 152 → Row) (x : Decor) := x.2 = pairSig r s x.1
def bv {n : Nat} (d : Nat) (a b : BitVec n) : BitVec n :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1,bv d x.2.1 y.2.1,bv d x.2.2 y.2.2)

theorem ofRows_bin {n : Nat} (r : Fin n → Row) (d : Nat) (a b : Sig) :
    ofRows r (bin d a b) = bv d (ofRows r a) (ofRows r b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ofRows_bit r (bin d a b) ⟨j,hj⟩
  rw [bit_bin,←ofRows_bit r a ⟨j,hj⟩,←ofRows_bit r b ⟨j,hj⟩] at h
  rw [h]
  unfold bv
  split_ifs <;> simp [hj]
theorem faithful_bin {r s x y} (d) (hx : faithful r s x) (hy : faithful r s y) :
    faithful r s (dbin d x y) := by
  change x.2 = _ at hx
  change y.2 = _ at hy
  simp only [faithful,dbin,pairSig,ofRows_bin,hx,hy]

def defaultDecor : Decor := (zero,0,0)
theorem faithful_default (r s) : faithful r s defaultDecor := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · change (0 : Bits).getLsbD j = (ofRows r zero).getLsbD j
    rw [show (ofRows r zero).getLsbD j = bit (r ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
  · change (0 : Bits).getLsbD j = (ofRows s zero).getLsbD j
    rw [show (ofRows s zero).getLsbD j = bit (s ⟨j,hj⟩) zero from ofRows_bit _ _ ⟨j,hj⟩,bit_zero]
    simp
theorem faithful_get {r s ws} (all : ∀ v ∈ ws, faithful r s v) (i : Nat) :
    faithful r s (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases e : ws[i]? with
  | none => exact faithful_default _ _
  | some v => exact all _ (List.mem_of_getElem? e)
def decodeBank (n : Nat) (bits : Nat) (ws : List Decor) : List Decor :=
  match n with
  | 0 => ws
  | k+1 =>
    let a := ws.getD (bits &&& 15) defaultDecor
    let b := ws.getD ((bits >>> 4) &&& 15) defaultDecor
    decodeBank k (bits >>> 10) (ws++[dbin ((bits >>> 8) &&& 3) a b])
theorem decode_faithful (n bits) (ws) (r s) (base : ∀ v ∈ ws, faithful r s v) :
    ∀ v ∈ decodeBank n bits ws, faithful r s v := by
  induction n generalizing ws bits with
  | zero => exact base
  | succ n ih =>
    apply ih
    intro v hv
    rcases List.mem_append.mp hv with hw | hz
    · exact base _ hw
    · obtain rfl := List.mem_singleton.mp hz
      exact faithful_bin _ (faithful_get base _) (faithful_get base _)

def asRow (cols : Nat → Bits) (i : Fin 152) : Row :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 9 => (cols j.val).getLsbD i.val))).toFin.cast
    (by simp [List.length_ofFn])
theorem coordinate0 : ∀ r : Row, bit r (inputs.getD 0 zero) = r.val.testBit 0 := by decide +kernel
theorem coordinate1 : ∀ r : Row, bit r (inputs.getD 1 zero) = r.val.testBit 1 := by decide +kernel
theorem coordinate2 : ∀ r : Row, bit r (inputs.getD 2 zero) = r.val.testBit 2 := by decide +kernel
theorem coordinate3 : ∀ r : Row, bit r (inputs.getD 3 zero) = r.val.testBit 3 := by decide +kernel
theorem coordinate4 : ∀ r : Row, bit r (inputs.getD 4 zero) = r.val.testBit 4 := by decide +kernel
theorem coordinate5 : ∀ r : Row, bit r (inputs.getD 5 zero) = r.val.testBit 5 := by decide +kernel
theorem coordinate6 : ∀ r : Row, bit r (inputs.getD 6 zero) = r.val.testBit 6 := by decide +kernel
theorem coordinate7 : ∀ r : Row, bit r (inputs.getD 7 zero) = r.val.testBit 7 := by decide +kernel
theorem coordinate8 : ∀ r : Row, bit r (inputs.getD 8 zero) = r.val.testBit 8 := by decide +kernel
theorem input_coords : ∀ (j : Fin 9) (r : Row),
    bit r (inputs.getD j.val zero) = r.val.testBit j.val := by
  intro j r
  fin_cases j
  · exact coordinate0 r
  · exact coordinate1 r
  · exact coordinate2 r
  · exact coordinate3 r
  · exact coordinate4 r
  · exact coordinate5 r
  · exact coordinate6 r
  · exact coordinate7 r
  · exact coordinate8 r
theorem asRow_bit (cols : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow cols i) (inputs.getD j.val zero) = (cols j.val).getLsbD i.val := by
  rw [input_coords]
  change (BitVec.ofBoolListLE (List.ofFn (fun h : Fin 9 => (cols h.val).getLsbD i.val))).getLsbD j.val = _
  simp only [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [j.isLt]
def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (selected m).map (fun (j,a) => (a,p j,q j))
theorem selected_entry {m j a} (h : (j,a) ∈ selected m) :
    j<9 ∧ a=inputs.getD j zero := by
  obtain ⟨v,hv,hh⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hv
  split at hh
  next =>
    cases hh
    exact ⟨hv,rfl⟩
  next => contradiction
theorem raw_faithful (m) (p q : Nat → Bits) :
    ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,rfl⟩ := selected_entry hv
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact (asRow_bit p ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm
  · exact (asRow_bit q ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (ofRows_bit _ _ ⟨i,hi⟩).symm

abbrev Cov := Bits × Bits × Bits

def addCov (z : Bits) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Decor) : Cov :=
  v.foldr (fun a c => addCov (column d a.2) c) (0,0,0)

def takeOne (c : Cov) (a : Bits) : Bits := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : Bits) : Bits :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : Bits) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : Bits) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : Bits) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Decor} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (column d a.2)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2



theorem cov_word (d : Bool) (v : List Decor) {r s} (good : ∀ a ∈ v, faithful r s a) :
    (coverage d v).1 = covered d (pairSig r s) (v.map Prod.fst) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (column d a.2 ||| (coverage d v).1) = column d (pairSig r s a.1) ||| _
    rw [show a.2=pairSig r s a.1 from good _ (by simp),ih (fun a ha => good a (by simp [ha]))]

def delOne (ws : List Decor) (a : Decor) (keep : Bool) :=
  if keep then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) :=
  delOne (delOne ws a ka) b kb

theorem delOne_perm {ws : List Decor} (a : Decor) (ha : a ∈ ws) :
    ws.Perm (a::ws.erase a) := List.perm_cons_erase ha

theorem cover_one {ws : List Decor} (d : Bool) (a : Decor) (ha : a ∈ ws) (keep : Bool) :
    (coverage d (delOne ws a keep)).1 =
      (if keep then (coverage d ws).1 else takeOne (coverage d ws) (column d a.2)) := by
  cases keep
  · change (coverage d (ws.erase a)).1 = takeOne (coverage d ws) _
    rw [cov_perm d (delOne_perm a ha)]
    exact (cov_one _ _).symm
  · rfl
theorem delTwo_perm {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (hne : a≠b) :
    ws.Perm (a::b::(ws.erase a).erase b) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm hne)).mpr hb
  exact (delOne_perm a ha).trans (List.Perm.cons _ (delOne_perm b hm))

theorem cover_two {ws : List Decor} (d : Bool) (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (ka kb : Bool) :
    (coverage d (delTwo ws a b ka kb)).1 =
      (if ka then (if kb then (coverage d ws).1 else takeOne (coverage d ws) (column d b.2))
       else if kb then takeOne (coverage d ws) (column d a.2)
       else takeTwo (coverage d ws) (column d a.2) (column d b.2)) := by
  cases ka <;> cases kb
  · change (coverage d ((ws.erase a).erase b)).1 = takeTwo (coverage d ws) _ _
    rw [cov_perm d (delTwo_perm a b ha hb ne)]
    exact (cov_two _ _ _).symm
  · exact cover_one d a ha false
  · exact cover_one d b hb false
  · rfl

def sameWords (a b : List Sig) := (a.all (fun x => b.contains x)) && (b.all (fun x => a.contains x))
theorem sameWords_sound {xs ys} (h : sameWords xs ys = true) : xs.toFinset=ys.toFinset := by
  simp only [sameWords,Bool.and_eq_true,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq] at h
  ext a
  simp only [List.mem_toFinset]
  exact ⟨h.1 a,h.2 a⟩


def keyWord (v : Sig) :=
  let n := v.toNat % 2305843009213693951
  ((n*n % 2305843009213693951)*(n+7)+971*n) % 2305843009213693951
def keySet (xs : List Sig) := xs.foldl (fun v x => v+keyWord x) 0

def eqF (a b : Sig) : Bool := Nat.beq a.toNat b.toNat
theorem eqF_eq (a b : Sig) : eqF a b = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp [eqF,BitVec.toNat_inj]
noncomputable def anyEq (m d : Sig) (l : List Sig) : Bool :=
  @List.rec Sig (fun _ => Bool) false (fun v _ ih => eqF (masked d v) m || ih) l
theorem anyEq_eq (m d : Sig) (l : List Sig) :
    anyEq m d l = (l.map (masked d)).any (fun v => v==m) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change (eqF (masked d v) m || anyEq m d vs) = _
    rw [ih,eqF_eq,List.map_cons,List.any_cons]
noncomputable def anyEq2 (m c d : Sig) (l : List Sig) : Bool :=
  @List.rec Sig (fun _ => Bool) false (fun v _ ih => eqF (masked d v) m || (eqF (masked d v) c || ih)) l
theorem anyEq2_eq (m c d : Sig) (l : List Sig) : anyEq2 m c d l = (anyEq m d l || anyEq c d l) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change (eqF (masked d v) m || (eqF (masked d v) c || anyEq2 m c d vs)) =
      ((eqF (masked d v) m || anyEq m d vs) || (eqF (masked d v) c || anyEq c d vs))
    rw [ih]
    cases eqF (masked d v) m <;> cases eqF (masked d v) c <;> cases anyEq m d vs <;> cases anyEq c d vs <;> rfl
noncomputable def availF (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) : Bool :=
  eqF (masked d a) zero || eqF (masked d a) d ||
    cond u (anyEq2 (masked d a) (masked d (neg a)) d pool) (anyEq (masked d a) d pool)
theorem availF_eq (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :
    availF u d pool a = availableB u d pool a := by
  cases u
  · simp only [availF,cond_false,availableB,eqF_eq,anyEq_eq,Bool.false_and,Bool.or_false]
  · simp only [availF,cond_true,anyEq2_eq,availableB,eqF_eq,anyEq_eq,Bool.true_and,Bool.or_assoc]
noncomputable def memF (x : Sig) (l : List Sig) : Bool :=
  @List.rec Sig (fun _ => Bool) false (fun v _ ih => eqF x v || ih) l
theorem memF_eq (x : Sig) (l : List Sig) : memF x l = l.contains x := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change (eqF x v || memF x vs) = _
    rw [ih,eqF_eq,List.contains_cons]
noncomputable def subF (a b : List Sig) : Bool :=
  @List.rec Sig (fun _ => Bool) true (fun v _ ih => memF v b && ih) a
theorem subF_eq (a b : List Sig) : subF a b = a.all (fun x => b.contains x) := by
  induction a with
  | nil => rfl
  | cons v vs ih =>
    change (memF v b && subF vs b) = _
    rw [ih,memF_eq,List.all_cons]
noncomputable def sameWordsF (a b : List Sig) : Bool := subF a b && subF b a
theorem sameWordsF_eq (a b : List Sig) : sameWordsF a b = sameWords a b := by
  simp only [sameWordsF,sameWords,subF_eq]
noncomputable def allF (u : Bool) (d : Sig) (pool : List Sig) (l : List Sig) : Bool :=
  @List.rec Sig (fun _ => Bool) true (fun v _ ih => availF u d pool v && ih) l
theorem allF_eq (u : Bool) (d : Sig) (pool : List Sig) (l : List Sig) :
    allF u d pool l = l.all (availableB u d pool) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change (availF u d pool v && allF u d pool vs) = _
    rw [ih,availF_eq,List.all_cons]
noncomputable def countF (d : Sig) (l : List Sig) : Nat :=
  @List.rec Sig (fun _ => Nat) 0
    (fun v _ ih => cond (eqF (masked d v) zero || eqF (masked d v) d) (Nat.succ ih) ih) l
theorem countF_eq (d : Sig) (l : List Sig) : countF d l = l.countP (isMaskedConstant d) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change cond (eqF (masked d v) zero || eqF (masked d v) d) (Nat.succ (countF d vs)) (countF d vs) = _
    rw [ih,eqF_eq,eqF_eq,List.countP_cons]
    change _ = _ + if (masked d v == zero || masked d v == d) = true then 1 else 0
    cases (masked d v == zero || masked d v == d) <;> rfl
noncomputable def scalarPoolCutF (u : Bool) (c : BoundPool) (k : Nat) (rest : List Sig) (op : Choice) : Bool :=
  allF u c.domain c.wires rest &&
    cond (availF u c.domain c.wires (choiceVal op))
      (Nat.blt (k+c.paid) (c.bound+countF c.domain (choiceVal op::rest)))
      (Nat.blt (k+c.paid+1) (c.bound+countF c.domain (choiceVal op::rest)) &&
        (allowedB u op.1 && (availF u c.domain c.wires op.2.1 && availF u c.domain c.wires op.2.2)))
theorem scalarPoolCutF_ok {u : Bool} {c : BoundPool} {k : Nat} {rest : List Sig} {op : Choice}
    (h : scalarPoolCutF u c k rest op = true) : scalarPoolCut u c k rest op = true := by
  simp only [scalarPoolCutF,allF_eq,availF_eq,countF_eq,Bool.and_eq_true] at h
  obtain ⟨hall,hc⟩ := h
  simp only [scalarPoolCut,choiceOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  cases hz : availableB u c.domain c.wires (choiceVal op)
  · rw [hz] at hc
    simp only [cond_false,Bool.and_eq_true,Nat.blt_eq] at hc
    refine ⟨⟨?_,hall⟩,Or.inr hc.2⟩
    simpa using hc.1
  · rw [hz] at hc
    simp only [cond_true,Nat.blt_eq] at hc
    refine ⟨⟨?_,hall⟩,Or.inl (by simp)⟩
    simpa using hc
noncomputable def anyP (f : BoundPool → Bool) (l : List BoundPool) : Bool :=
  @List.rec BoundPool (fun _ => Bool) false (fun p _ ih => f p || ih) l
theorem anyP_eq (f : BoundPool → Bool) (l : List BoundPool) : anyP f l = l.any f := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change (f v || anyP f vs) = _
    rw [ih,List.any_cons]
noncomputable def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  anyP (fun p => scalarPoolCutF u p k rest op) pools ||
    (links (keySet (choiceVal op::rest))).any (sameWordsF (choiceVal op::rest))

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag xs, xs ∈ links tag → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,anyP_eq,sameWordsF_eq,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨p,hp,ok⟩ | ⟨xs,hx,ok⟩
  · exact scalarPoolCut_sound (pValid _ hp) nd (scalarPoolCutF_ok ok)
  · rw [sameWords_sound ok]
    exact lValid _ _ hx

abbrev CovPair := Cov × Bool
def preCov (u : Bool) (ws : List Decor) : CovPair := (coverage (!u) ws,u)
def restCov (v : Cov) (a b : Bits) (ka kb : Bool) :=
  if ka then (if kb then v.1 else takeOne v b) else if kb then takeOne v a else takeTwo v a b

theorem delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k
  · exact List.erase_sublist
  · exact List.Sublist.refl _
theorem keep_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) :
    (delTwo ws a b ka kb).Sublist ws := (delOne_sub _ _ _).trans (delOne_sub _ _ _)
theorem len_keep (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a≠b) :
    (delTwo ws a b ka kb).length =
      ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne (Ne.symm ne)).mpr hb
  cases ka <;> cases kb <;> simp [delTwo,delOne,List.length_erase_of_mem ha,List.length_erase_of_mem hb,List.length_erase_of_mem hm]

def movedChoice (op : Nat) (a b : Decor) : Choice := (op,a.1,b.1)

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List (List Sig))
noncomputable def evalMove (c : NodeContext) (op : Nat) (a b z : Decor) (ka kb : Bool) :=
  let (cap,n,ws,cov,pools,links) := c
  let len := 1+(n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len>cap then true else
    let d := !cov.2
    let rs := restCov cov.1 (column d a.2) (column d b.2) ka kb
    if (rs ||| column d z.2) != BitVec.allOnes 152 then true else
    if !properB z.1 || ws.any (fun v => v.1==z.1) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChild cov.2 pools links (cap-1) rest (movedChoice op a b)

def moveFront (ws : List Decor) (op : Nat) (a b : Decor) (ka kb : Bool) :=
  (dbin op a b).1 :: (delTwo ws a b ka kb).map Prod.fst
theorem evalMove_sound {u raw T r s ws pools links cap a b op ka kb}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a≠b) (hcap : 0<cap)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (pro : proper (dbin op a b).1) (fresh : (dbin op a b).1 ∉ ws.map Prod.fst)
    (test : evalMove (cap,ws.length,ws,preCov u ws,pools,links) op a b (dbin op a b) ka kb = true) :
    Impossible u T (cap-1) (moveFront ws op a b ka kb).toFinset := by
  let z := dbin op a b
  let rest := delTwo ws a b ka kb
  let child := z.1 :: rest.map Prod.fst
  have sub : rest.Sublist ws := keep_sub _ _ _ _ _
  have ndc : child.Nodup := List.nodup_cons.mpr ⟨fun hm => fresh ((sub.map _).subset hm),
    nd.sublist (sub.map _)⟩
  have fr : ws.any (fun v => v.1==z.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp hh
    exact fresh (beq_iff_eq.mp he ▸ List.mem_map_of_mem hx)
  have pp : properB z.1 = true := by simpa [properB,proper] using pro
  have leq : 1+(ws.length-(if ka then 0 else 1)-(if kb then 0 else 1)) = child.length := by
    change _ = (z.1::rest.map Prod.fst).length
    rw [List.length_cons,List.length_map,len_keep _ _ _ _ _ ha hb ne,Nat.add_comm 1]
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k+1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have len : child.length ≤ cap := by omega
  unfold evalMove at test
  change (if 1+(ws.length-_ - _) > cap then true else _) = true at test
  rw [leq,if_neg (by omega)] at test
  have sep := cover_required h (pair_sep pairs)
  let d := !u
  have g : (coverage d rest).1 = covered d (pairSig r s) (rest.map Prod.fst) :=
    cov_word _ _ (fun v hv => faith _ (sub.subset hv))
  have rz : (coverage d rest).1 = restCov (coverage d ws) (column d a.2) (column d b.2) ka kb :=
    cover_two d a b ha hb ne ka kb
  have hf := faithful_bin op (faith _ ha) (faith _ hb)
  change column d (pairSig r s z.1) ||| covered d (pairSig r s) (rest.map Prod.fst) = _ at sep
  change z.2 = pairSig r s z.1 at hf
  rw [←hf,←g,rz,BitVec.or_comm] at sep
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 152 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
  rw [be,pp,fr] at test
  exact closeChild_sound (op:=movedChoice op a b) (rest:=rest.map Prod.fst) pv lv ndc test k hk h

noncomputable def testPair (ctx : NodeContext) (a b : Decor) (op : Nat) :=
  let z := dbin op a b
  let attempt := evalMove ctx op a b z
  attempt false false && attempt true false && attempt false true && attempt true true
def opsOf (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]
theorem opsOf_mem {u d} (h : allowed u d) : d ∈ opsOf u := by
  rcases allowed_four h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> simp [opsOf]
  · cases u <;> simp [opsOf]
  · simp [opsOf]
  · simp [opsOf]
def M152 : Nat := 2^152-1
theorem not152 (x : Bits) : (~~~x).toNat = x.toNat ^^^ M152 := by
  rw [BitVec.not_def,BitVec.toNat_xor,BitVec.toNat_allOnes,Nat.xor_comm]
  rfl
def natBv (d x y : Nat) : Nat :=
  cond (Nat.beq d 0) (x &&& y) (cond (Nat.beq d 1) (x ||| y)
    (cond (Nat.beq d 2) (x &&& (y ^^^ M152)) ((x ^^^ M152) &&& y)))
theorem natBv_eq (d : Nat) (a b : Bits) : (bv d a b).toNat = natBv d a.toNat b.toNat := by
  match d with
  | 0 => simp [bv,natBv]
  | 1 => simp [bv,natBv]
  | 2 =>
    rw [show bv 2 a b = a &&& ~~~b from rfl,BitVec.toNat_and,not152]
    rfl
  | n+3 =>
    have e : bv (n+3) a b = ~~~a &&& b := by
      unfold bv
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rw [e,BitVec.toNat_and,not152]
    rfl
def natCol (d : Bool) (x y : Nat) : Nat := cond d (x &&& (y ^^^ M152)) (x ^^^ y)
theorem natCol_eq (d : Bool) (s : Bits × Bits) : (column d s).toNat = natCol d s.1.toNat s.2.toNat := by
  cases d
  · rw [show column false s = s.1 ^^^ s.2 from rfl,BitVec.toNat_xor]
    rfl
  · rw [show column true s = s.1 &&& ~~~s.2 from rfl,BitVec.toNat_and,not152]
    rfl
def covFail (d : Bool) (t : Bits) (op : Nat) (a b : Decor) : Bool :=
  !(Nat.beq (t.toNat ||| natCol d (natBv op a.2.1.toNat b.2.1.toNat) (natBv op a.2.2.toNat b.2.2.toNat)) M152)
theorem covFail_eq (d : Bool) (t : Bits) (op : Nat) (a b : Decor) :
    covFail d t op a b = ((t ||| column d (dbin op a b).2) != BitVec.allOnes 152) := by
  have e : (t ||| column d (dbin op a b).2).toNat =
      t.toNat ||| natCol d (natBv op a.2.1.toNat b.2.1.toNat) (natBv op a.2.2.toNat b.2.2.toNat) := by
    rw [BitVec.toNat_or,natCol_eq]
    simp only [dbin,natBv_eq]
  unfold covFail
  rw [←e]
  generalize (t ||| column d (dbin op a b).2) = X
  by_cases h : X = BitVec.allOnes 152
  · subst h
    decide
  · have h3 : X.toNat ≠ M152 := fun q => h (BitVec.eq_of_toNat_eq (by rw [q,BitVec.toNat_allOnes]; rfl))
    have h4 : Nat.beq X.toNat M152 = false := by
      cases hb : Nat.beq X.toNat M152
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h3
    rw [bne_iff_ne.mpr h,h4]
    rfl
noncomputable def allD (f : Decor → Bool) (l : List Decor) : Bool :=
  @List.rec Decor (fun _ => Bool) true (fun v _ ih => f v && ih) l
theorem allD_eq (f : Decor → Bool) (l : List Decor) : allD f l = l.all f := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change (f v && allD f vs) = _
    rw [ih,List.all_cons]
def opsAll (u : Bool) (f : Nat → Bool) : Bool := f 0 && (f 1 && cond u (f 2 && f 3) true)
theorem opsAll_eq (u : Bool) (f : Nat → Bool) : opsAll u f = (opsOf u).all f := by
  cases u <;> simp [opsAll,opsOf]
theorem or_ones_and {n : Nat} (x y z : BitVec n) (h : (x &&& y) ||| z = BitVec.allOnes n) :
    x ||| z = BitVec.allOnes n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun w => w.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true] at hb ⊢
  cases hx : x.getLsbD i <;> simp_all
theorem takeTwo_right (c : Cov) (a b : Bits) :
    takeTwo c a b = takeOne c b &&& ~~~((c.2.1 &&& a) ||| (c.2.2 &&& (a &&& b))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo, takeOne, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
def quickPair (c : NodeContext) (a b : Decor) (op : Nat) : Bool :=
  if Nat.blt c.1 c.2.1 then
    (takeTwo c.2.2.2.1.1 (column (!c.2.2.2.1.2) a.2) (column (!c.2.2.2.1.2) b.2) ||| column (!c.2.2.2.1.2) (dbin op a b).2) != BitVec.allOnes 152
  else Nat.blt c.1 (c.2.1+1) &&
    (((takeOne c.2.2.2.1.1 (column (!c.2.2.2.1.2) b.2) ||| column (!c.2.2.2.1.2) (dbin op a b).2) != BitVec.allOnes 152) &&
     ((takeOne c.2.2.2.1.1 (column (!c.2.2.2.1.2) a.2) ||| column (!c.2.2.2.1.2) (dbin op a b).2) != BitVec.allOnes 152))
theorem evalMove_cov {cap n : Nat} {ws : List Decor} {cov : CovPair} {pools : List BoundPool}
    {links : Nat → List (List Sig)} {op : Nat} {a b z : Decor} {ka kb : Bool}
    (h : (restCov cov.1 (column (!cov.2) a.2) (column (!cov.2) b.2) ka kb ||| column (!cov.2) z.2) ≠ BitVec.allOnes 152) :
    evalMove (cap,n,ws,cov,pools,links) op a b z ka kb = true := by
  unfold evalMove
  change (if 1+(n-_ - _) > cap then true else if (restCov cov.1 (column (!cov.2) a.2) (column (!cov.2) b.2) ka kb ||| column (!cov.2) z.2) != BitVec.allOnes 152 then true else _) = true
  by_cases hlen : 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1)) > cap
  · rw [if_pos hlen]
  · rw [if_neg hlen,if_pos (bne_iff_ne.mpr h)]
theorem evalMove_long {cap n : Nat} {ws : List Decor} {cov : CovPair} {pools : List BoundPool}
    {links : Nat → List (List Sig)} {op : Nat} {a b z : Decor} {ka kb : Bool}
    (h : 1+(n-(if ka then 0 else 1)-(if kb then 0 else 1)) > cap) :
    evalMove (cap,n,ws,cov,pools,links) op a b z ka kb = true := by
  unfold evalMove
  change (if 1+(n-_ - _) > cap then true else _) = true
  rw [if_pos h]
theorem quickPair_ok {c : NodeContext} {a b : Decor} {op : Nat} (h : quickPair c a b op = true) :
    testPair c a b op = true := by
  obtain ⟨cap,n,ws,cov,pools,links⟩ := c
  unfold quickPair at h
  simp only [testPair,Bool.and_eq_true]
  split at h
  next hlt =>
    have hl : cap < n := by simpa using hlt
    have hf := bne_iff_ne.mp h
    exact ⟨⟨⟨evalMove_cov (ka:=false) (kb:=false) hf,evalMove_long (ka:=true) (kb:=false) (by simp <;> omega)⟩,
      evalMove_long (ka:=false) (kb:=true) (by simp <;> omega)⟩,evalMove_long (ka:=true) (kb:=true) (by simp <;> omega)⟩
  next =>
    simp only [Bool.and_eq_true,Nat.blt_eq,bne_iff_ne,ne_eq] at h
    obtain ⟨hl,hb,ha⟩ := h
    have hf : (takeTwo cov.1 (column (!cov.2) a.2) (column (!cov.2) b.2) ||| column (!cov.2) (dbin op a b).2) ≠ BitVec.allOnes 152 := by
      intro e
      rw [takeTwo_right] at e
      exact hb (or_ones_and _ _ _ e)
    exact ⟨⟨⟨evalMove_cov (ka:=false) (kb:=false) hf,evalMove_cov (ka:=true) (kb:=false) hb⟩,
      evalMove_cov (ka:=false) (kb:=true) ha⟩,evalMove_long (ka:=true) (kb:=true) (by simp <;> omega)⟩
theorem pairQ {c : NodeContext} {a b : Decor} {op : Nat}
    (h : (quickPair c a b op || testPair c a b op) = true) : testPair c a b op = true := by
  rcases Bool.or_eq_true_iff.mp h with q | t
  · exact quickPair_ok q
  · exact t
def quickPairN (c : NodeContext) (a b : Decor) (op : Nat) : Bool :=
  if Nat.blt c.1 c.2.1 then
    covFail (!c.2.2.2.1.2) (takeTwo c.2.2.2.1.1 (column (!c.2.2.2.1.2) a.2) (column (!c.2.2.2.1.2) b.2)) op a b
  else Nat.blt c.1 (c.2.1+1) &&
    (covFail (!c.2.2.2.1.2) (takeOne c.2.2.2.1.1 (column (!c.2.2.2.1.2) b.2)) op a b &&
     covFail (!c.2.2.2.1.2) (takeOne c.2.2.2.1.1 (column (!c.2.2.2.1.2) a.2)) op a b)
theorem quickPairN_eq (c : NodeContext) (a b : Decor) (op : Nat) :
    quickPairN c a b op = quickPair c a b op := by
  simp only [quickPairN,quickPair,covFail_eq]
noncomputable def testRow (ctx : NodeContext) (a : Decor) (bs : List Decor) :=
    allD (fun b => opsAll ctx.2.2.2.1.2 (fun op => quickPairN ctx a b op || testPair ctx a b op)) bs
noncomputable def testAll (ctx : NodeContext) : List Decor → Bool
  | [] => true
  | a::bs => testRow ctx a bs && testAll ctx bs

theorem all_binary {ctx ws} (h : testAll ctx ws=true) {a b : Decor} (ha : a∈ws) (hb : b∈ws)
    (ne : a≠b) : (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx a b d=true) ∨
      (∀ d, allowed ctx.2.2.2.1.2 d → testPair ctx b a d=true) := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [testAll,Bool.and_eq_true,testRow,allD_eq,opsAll_eq,quickPairN_eq,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd => pairQ (h.1 b bm d (opsOf_mem hd))
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd => pairQ (h.1 a haTail d (opsOf_mem hd))
      · exact ih h.2 haTail hbTail

theorem testPair_at {ctx a b d} (h : testPair ctx a b d = true) (ka kb : Bool) :
    evalMove ctx d a b (dbin d a b) ka kb = true := by
  simp only [testPair,Bool.and_eq_true] at h
  cases ka <;> cases kb <;> first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2

theorem keep_mem {v : List Sig} {w : Sig} (a : Sig) (k : Bool) :
    w ∈ kept k a v ↔ (w=a ∧ k=true) ∨ w∈v := by cases k <;> simp [kept]
theorem mem_delone {v : List Decor} (nd : v.Nodup) (a w : Decor) (k : Bool) :
    w ∈ delOne v a k ↔ w∈v ∧ (w≠a ∨ k=true) := by
  cases k <;> simp [delOne,nd.mem_erase_iff,and_comm]

theorem unique_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (eq : a.1=b.1) : a=b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact False.elim (hn (eq ▸ List.mem_map_of_mem hbTail))
    · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem haTail))
    · exact ih ht haTail hbTail

theorem kept_value {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ka kb : Bool) (v : Sig) :
    v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
    v ∈ ws.map Prod.fst ∧ (v≠a.1 ∨ ka=true) ∧ (v≠b.1 ∨ kb=true) := by
  have wn := nd.of_map
  have dn := wn.sublist (delOne_sub ws a ka)
  simp only [delTwo,List.mem_map,mem_delone wn,mem_delone dn]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,hw.1.1,rfl⟩,hw.1.2.imp (fun ne eq => ne (unique_value nd hw.1.1 ha eq)) id,
          hw.2.imp (fun ne eq => ne (unique_value nd hw.1.1 hb eq)) id⟩
  · rintro ⟨⟨w,hm,rfl⟩,h1,h2⟩
    exact ⟨w,⟨⟨hm,h1.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,
        h2.imp (fun ne eq => ne (congrArg Prod.fst eq)) id⟩,rfl⟩

theorem binary_front {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a∈ws) (hb : b∈ws) (ne : a.1≠b.1) (d : Nat) (ka kb : Bool) :
    (moveFront ws d a b ka kb).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  ext v
  have av := List.mem_map_of_mem (f:=Prod.fst) ha
  have bv' := List.mem_map_of_mem (f:=Prod.fst) hb
  simp only [moveFront,childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    kept_value nd ha hb,keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,dbin]
  by_cases va : v=a.1 <;> by_cases vb : v=b.1 <;> cases ka <;> cases kb <;> simp_all

theorem childTwo_swap {u} (v : List Sig) (nd : v.Nodup) (a b : Sig) (d : Nat) (hd : allowed u d) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  ext x
  simp only [childTwo,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,
    keep_mem,(nd.erase _).mem_erase_iff,nd.mem_erase_iff,bin_flip hd a b]
  tauto

theorem node_sound {u raw T r s ws pools links cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ p ∈ pools, ValidPool u raw T p)
    (lv : ∀ tag xs, xs ∈ links tag → Impossible u T (cap-1) (List.toFinset xs))
    (checks : testAll (cap,ws.length,ws,preCov u ws,pools,links) ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    obtain ⟨hS,_⟩ := h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a≠b := fun e => ne (congrArg Prod.fst e)
  have one (a b : Decor) (d : Nat) (aa : a∈ws) (bb : b∈ws) (ne' : a.1≠b.1) (ka kb : Bool)
      (pr : proper (bin d a.1 b.1)) (fr : bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test : testPair (cap,ws.length,ws,preCov u ws,pools,links) a b d = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e => ne' (congrArg Prod.fst e)) hc' pv lv
      pr fr (testPair_at test ka kb)
  rcases all_binary checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)


theorem agree_inputs (r s : Row) (h : ∀ a ∈ inputs, bit r a = bit s a) : r=s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<9
  · let i : Fin 9 := ⟨j,hj⟩
    have hm : inputs.getD i.val zero ∈ inputs := by
      rw [← input_list]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (input_coords i r).symm.trans ((h _ hm).trans (input_coords i s))
  · have le : 512 ≤ 2^j := by
      change 2^9 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le r.isLt le)).trans
      (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le s.isLt le)).symm

def composedOK (p q : List Move) := inputs.all (fun a => movedWord p (movedWord q a) == a)
theorem composed_id {p q} (h : composedOK p q = true) (r : Row) :
    movedRow q (movedRow p r) = r := by
  apply agree_inputs
  intro a ha
  rw [←bit_moved,←bit_moved]
  have eq := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
  rw [eq]

def autoOK (T : Sig) (p : List Move) :=
  (movedWord p T == T) && composedOK p p.reverse && composedOK p.reverse p
theorem rotate_excluded {u T n} {ws : List Sig} (hi : Impossible u T n ws.toFinset)
    (p : List Move) (ok : autoOK T p = true) : Impossible u T n (ws.map (movedWord p.reverse)).toFinset := by
  simp only [autoOK,Bool.and_eq_true,beq_iff_eq] at ok
  have onto : Function.Surjective (movedRow p) := fun r => ⟨movedRow p.reverse r,composed_id ok.2 r⟩
  intro k hk h
  have run := live_rename h (movedRow p) onto
  have goal : rename (movedRow p) T = T := (moved_eq_rename p T).symm.trans ok.1.1
  have inv (x : Sig) : rename (movedRow p) (movedWord p.reverse x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change bit ⟨j,hj⟩ _ = bit ⟨j,hj⟩ _
    rw [bit_rename,bit_moved,composed_id ok.1.2]
  have back : (ws.map (movedWord p.reverse)).toFinset.image (rename (movedRow p)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
      simpa only [inv] using hw
    · intro ha
      exact ⟨_,⟨a,ha,rfl⟩,inv a⟩
  rw [goal,back] at run
  exact hi k hk run

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/8192
  let shift := pos % 8192
  let lo := word i >>> shift
  if shift+len ≤ 8192 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (8192-shift))) &&& ((1 <<< len)-1)


def selectLive {α : Type} (bits : Nat) : List α → List α
  | [] => []
  | w::ws => if bits &&& 1 == 1 then w::selectLive (bits >>> 1) ws else selectLive (bits >>> 1) ws
theorem selectLive_sub {α : Type} (bits : Nat) (ws : List α) : (selectLive bits ws).Sublist ws := by
  induction ws generalizing bits with
  | nil => exact List.Sublist.slnil
  | cons a ws ih =>
    unfold selectLive
    split
    · exact List.Sublist.cons₂ _ (ih _)
    · exact List.Sublist.cons _ (ih _)


end PEqualNP.Outside.L_meta_48825.Model

namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Atlas := Nat × List Decor × Sig × (Nat → Nat) × (Nat → Nat → Nat) ×
  (Nat → Nat → Nat) × (Nat → Nat → Nat)

def top (g : Atlas) := g.1
def first (g : Atlas) := g.2.1
def target (g : Atlas) := g.2.2.1
def count (g : Atlas) := g.2.2.2.1
def record (g : Atlas) := g.2.2.2.2.1
def tip (g : Atlas) := g.2.2.2.2.2.1
def locate (g : Atlas) := g.2.2.2.2.2.2
def items (g : Atlas) (k i : Nat) : List Decor :=
  let d := top g-k
  let v := record g k i
  selectLive (v >>> (10*d)) (decodeBank d v (first g))
def vals (g : Atlas) (k i : Nat) := (items g k i).map Prod.fst
def roots (g : Atlas) := (first g).map Prod.fst

def tips (raw : List Sig) (v : Nat) : Nat → List Choice
  | 0 => []
  | n+1 =>
    let a := raw.getD (v % 16) zero
    let b := raw.getD (v / 16 % 16) zero
    let op := v / 256 % 4
    (op,a,b)::tips (raw++[bin op a b]) (v >>> 10) n
def mirrorSteps : List Move := []

def variant (g : Atlas) (code : Nat) (ws : List Sig) : List Sig :=
  if code % 2 == 1 && autoOK (target g) mirrorSteps then ws.map (movedWord mirrorSteps.reverse) else ws

theorem variant_ok {g k ws} (h : Impossible true (target g) k (List.toFinset ws)) (code : Nat) :
    Impossible true (target g) k (variant g code ws).toFinset := by
  unfold variant
  split
  next e =>
    simp only [Bool.and_eq_true] at e
    exact rotate_excluded h _ e.2
  next => exact h

def links (g : Atlas) (k tag : Nat) : List (List Sig) :=
  let code := locate g k tag
  let row := code / 2
  if row < count g k then [variant g code (vals g k row)] else []

def segment (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && segment test start n

theorem segmentRange {test start n} (h : segment test start n=true) (i : Nat)
    (lo : start ≤ i) (hi : i<start+n) : test i=true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    simp only [segment,Bool.and_eq_true] at h
    by_cases eq : i=start+n
    · exact eq.symm ▸ h.1
    · exact ih h.2 (lt_of_le_of_ne (Nat.le_of_lt_succ hi) eq)

end PEqualNP.Outside.L_meta_48825

namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
def Rq:Nat→Nat
  | 0=>0xa6f84135f082cbe10497c208cf84171f082e7821ecf04399e005d3c10ea7821e4f00289e087e3c10ec780168f001e1e087aba1165740272e845a5d0098ba01217422f8e845b1d08ba3a00787422d0e8458db093cb612696c0462d849e9b09353600726c24f0d849c1b0931ae14755c28cab810c570a3b2e14665c28e4b8518970a3a2e00633c30ca7861a4f0c371e18663c30d47801b0f0c321e186cf22349e446e3c88d4790130f22341e446f1c88d63900b4722348e446e1c88d43911b0722365d44a8ba805c7512a8ea2561d408e9a89553500b26a0144d44ae1a89543512a6da2965b4528b68a526d14b0da296cb45299680592d00a25a2968b4529168a535d18a2ba0159746292e84145d18ae3a314c7402a8e80511d18ac3a0153cc4cc798990f30138e62651cc04c39811cb31329662662cc04859899c331325d62a63ac5487580926b1530d62a41ac54d558a92ab1531560242ac54d158a92db1929b632436c04b2d8c925b0828b6024a6c04a4d80909b192c3632639c588738b19671622ce08619c088d38b18a716214e2c649c58a6b8d10d71a22ae34515c6882b8d11971a292e04545c689678e10cf1c269e38453c1092784118f1c251e084c3c70f1c10f63821f47043c8e04661c20f43821f0702340e087e9a11753410f26845c4d08b61a21743412b06824ecb09399612792c24c25889e8b0939160a582c24ee3851cc70a3a8e08711c28ec3851c87061a0e147cb22369642662c88d85911ac3243686422e0c849d5512b2aa1531544ac2a895d1512b22a2570544ac0a89594d14b49a2961345298692590d0c341a11634c4ca299198530b092646624c28e098498cb1534962a612c54d458a988b1534162a602c54c638b194716308e2c461c98c438519070c3c7123a8e24761c48e83888cc3143a8624760c44681891c2694590d28b41a496514a2d22925b0522340a496b2c94d25929a8b253416446b0c94d21911a832234064a6cb293516514b0ca4d41949ac9293512526b04a4d40949a8aa9544554aa0aa345454aa88a95541512a69a5945345292696504d2ca61a594434b29068a58e32721c64e618c9c8318a98a32701468e608c9ca699590d32b28a656414c68a498990932b2826564b2cb486596924b2d20962a4a2c5484596920b2d018e9c451cb88238d11872e210e2c441cb861839e43043f06067c0c0cf5142ae22855d050ab80a15730c2cf21839c830b3c060e74922b612456d048adc0909aa8a1d61146ac828b5c050a91862e610c5ce41879c030f34512ba0a2575044aec08895a491da0926b4824b6c048a99451ea08a6d4414bac028958c31f20865e420cbcc018a9430abc061579042af00855e228add0513b8822b74044ee124aec0495d8412bb4024f68a29f40455e820add40149a061af90433f0106be400cfc
  | 1=>0x10410f90426f10446e1049ec1053e81063e01043e0107bc0111b8011bb00137a0018fa37c00eaf801e5f00373e00767c00f4f801a9f003e3e00747c00cdf402cbe80517d00acfa0171f402b9e805b3d00a67a0174f402a9e80593d00bc7a0158f40297d8094fb0131f60243ec04b3d809c7b0128f6026aec0495d809cbb0129760262ec04f1d8094f70231ee0465dc08e3b81187702236e0472dc08a5b811d370225de0863bc109b782196f0422de0846bc10d578212af04365e084b7c2
  | _=>0
def S5 (j:Nat):=packedAt Rq (23*j) 6
def Q0 (j:Nat):=packedAt Rq (23*j+6) 4
def Sb (j:Nat):=packedAt Rq (23*j+10) 6
def Rs (j:Nat):=packedAt Rq (23*j+16) 6
def QA:Sig:=0xfee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080
def Q2 (j:Nat):Sig:=movedWord (fixRows (Sb j ^^^ Rs j) (Rs j)) QA
def RQ (j:Nat):=packedAt Rq (23*j+22) 1 == 1
def Q1 (j:Nat):List Sig:=(selected (S5 j)).map Prod.snd
def QL (j:Nat):Sig :=
  ((selected (Sb j)).map fun (v,w)=>if (Rs j).testBit v then w else neg w).foldl (· &&& ·) one
def Sa (j:Nat):List Move:=fixRows (63 ^^^ (S5 j ||| Rs j)) (Rs j)
def Ru (j v:Nat):Nat :=
  let T:=Q2 j
  ((List.range 64).find? fun r=>!r.testBit v &&
    (T.getLsbD r != T.getLsbD (r+2^v))).getD 0
def QD (j:Nat):List (Sig×Row×Row) :=
  (selected (S5 j)).map fun (v,w) =>
    let r:=Ru j v
    (w,Fin.ofNat 512 r,Fin.ofNat 512 (r+2^v))
def Qs (j:Nat):Bool :=
  if RQ j then properB (Q2 j) && checkEssential (Q2 j) (Q1 j) (QD j) &&
    decide (((QD j).map Prod.fst).toFinset.card-1=Q0 j)
  else true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem RR:(List.range 422).all Qs=true:=by decide +kernel
theorem Rp (j:Nat) (hj:j<422) (hc:RQ j=true) :
    Lower true (Q1 j) (Q2 j) (Q0 j):=by
  have h:=List.all_eq_true.mp RR j (List.mem_range.mpr hj)
  simp only [Qs,hc,ite_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have low:=lower_count (u:=true) (proper_of _ h.1.1) (QD j) h.1.2
  rw [h.2] at low
  exact low
theorem Q3 {raw T} (j:Nat)
    (ok:checkMap (Sa j) raw T (Q1 j) (Q2 j)=true)
    (domain:movedWord (Sa j) (QL j)=one)
    (pr:properB (Q2 j)=true)
    (low:Lower true (Q1 j) (Q2 j) (Q0 j)) :
    Slice true raw T (QL j) (Q0 j) :=
  slice_correct ok domain (proper_of _ pr) low
def QH:List Sig:=(selected 63).map Prod.snd
def Qo (j:Nat):Bool :=
  properB (Q2 j) && (movedWord (Sa j) (QL j) == one) &&
    checkMap (Sa j) QH QA (Q1 j) (Q2 j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem RE:(List.range 422).all Qo=true:=by decide +kernel
theorem RS (j:Nat) (hj:j<422)
    (low:Lower true (Q1 j) (Q2 j) (Q0 j)) :
    Slice true QH QA (QL j) (Q0 j):=by
  have h:=List.all_eq_true.mp RE j (List.mem_range.mpr hj)
  simp only [Qo,Bool.and_eq_true,beq_iff_eq] at h
  exact Q3 j h.2 h.1.2 h.1.1 low
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
def RL:Nat:=0x77a50f6780d9c0ae6cee373d0d8f2355a8d13033618c5242f5a8b9282d310a50a275a89928232888924214c0750a19208590a153c84cf4123b844a2103103cfc0d3d02cf20a3b82482062080ca201
def QN (i:Nat):=(RL >>> (18*i)) % 512
def QX (i:Nat):=(RL >>> (18*i+9)) % 512
def So (j c:Nat):List (Sig×Row×Row) :=
  (QD j).filter fun x=>!(Q1 c).contains x.1
def R7 (i:Nat):Bool :=
  let j:=QN i
  let c:=QX i
  properB (Q2 j) && properB (Q2 c) &&
    checkLift (Sa c) (Q2 j) (Q1 j) (Q1 c) (Q2 c) (So j c) &&
    decide (Q0 c + ((So j c).map Prod.fst).toFinset.card=Q0 j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Rr:(List.range 35).all R7=true:=by decide +kernel
theorem Q7 (i:Fin 35)
    (low:Lower true (Q1 (QX i.val)) (Q2 (QX i.val)) (Q0 (QX i.val))) :
    Lower true (Q1 (QN i.val)) (Q2 (QN i.val)) (Q0 (QN i.val)):=by
  have h:=List.all_eq_true.mp Rr i.val (List.mem_range.mpr i.isLt)
  simp only [R7,Bool.and_eq_true,decide_eq_true_eq] at h
  have lifted:=lift_ok (u:=true) h.1.2 (proper_of _ h.1.1.1) (proper_of _ h.1.1.2) low
  rw [h.2] at lifted
  exact lifted
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
def Qh:Nat:=0x30215a2d08000001810ad068c000000c0856773400006082a4c82c300000040514415d8000001828a20ad400000101491054c00000060848829800000000502414a0000000028120a4800000000c09050a00000082a48827e00000031524413d00000018a92209e4000000c549104ee00000000824826200000000522412880000000201028a800000100850143c000000604280a1a
def QO (i:Nat):=(Qh >>> (61*i)) % 512
def QY (i:Nat):=(Qh >>> (61*i+9)) % 512
def S1 (i:Nat):List Move :=
  (List.range ((Qh >>> (61*i+18)) % 8)).map fun k =>
    swapRows ((Qh >>> (61*i+21+8*k)) % 256)
def R9 (i:Nat):Bool :=
  let j:=QO i
  let c:=QY i
  properB (Q2 j) && properB (Q2 c) &&
    checkLift (S1 i) (Q2 j) (Q1 j) (Q1 c) (Q2 c) [] &&
    decide (Q0 c=Q0 j)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem Rt:(List.range 20).all R9=true:=by decide +kernel
theorem QE (i:Fin 20)
    (low:Lower true (Q1 (QY i.val)) (Q2 (QY i.val)) (Q0 (QY i.val))) :
    Lower true (Q1 (QO i.val)) (Q2 (QO i.val)) (Q0 (QO i.val)):=by
  have h:=List.all_eq_true.mp Rt i.val (List.mem_range.mpr i.isLt)
  simp only [R9,Bool.and_eq_true,decide_eq_true_eq] at h
  have lifted:=lift_ok (u:=true) h.1.2 (proper_of _ h.1.1.1) (proper_of _ h.1.1.2) low
  simpa only [List.map_nil,List.toFinset_nil,Finset.card_empty,Nat.add_zero,h.2] using lifted
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825.ToolchainStatic
open PEqualNP.Outside.L_meta_48825 PEqualNP.Outside.L_meta_48825.Model
def Qj (g:Atlas) (k i:Nat):List Choice:=tips (roots g) (record g k i) (top g-k)
def Rw (cuts:List Nat) (g:Atlas) (k i:Nat) (code:Nat×Nat):Option BoundPool :=
  let j:=cuts.getD code.1 0
  materialize true (roots g) (selectLive code.2 (Qj g k i)) (QL j) (Q0 j)
def RY (cuts:List Nat) (selectors:Nat→Nat→List (Nat×Nat))
    (g:Atlas) (k i:Nat):List BoundPool :=
  (selectors k i).filterMap (Rw cuts g k i)
noncomputable def QC (cuts:List Nat) (selectors:Nat→Nat→List (Nat×Nat))
    (g:Atlas) (k i:Nat):Bool :=
  let ws:=items g k i
  let vs:=ws.map Prod.fst
  decide vs.Nodup && !vs.contains (target g) &&
    testAll (k,ws.length,ws,preCov true ws,RY cuts selectors g k i,links g (k-1)) ws
def Qm (cuts:List Nat) (selectors:Nat→Nat→List (Nat×Nat))
    (g:Atlas) (r s:Fin 152→Row) :=
  properPairs (target g) r s ∧ (∀ a ∈ first g,faithful r s a) ∧
    ∀ k i,i < count g k→∀ c ∈ selectors k i,
      Slice true (roots g) (target g) (QL (cuts.getD c.1 0)) (Q0 (cuts.getD c.1 0))
lemma RD {cuts selectors g r s} (ready:Qm cuts selectors g r s) (k:Nat)
    (good:∀ l ≤ k,∀ i < count g l,QC cuts selectors g l i=true) :
    ∀ i < count g k,Impossible true (target g) k (vals g k i).toFinset:=by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h:=good k (by omega) i hi
    simp only [QC,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    by_cases hk:k=0
    · subst k
      intro n cap run
      have:n=0:=by omega
      subst n
      have hm:target g ∈ (vals g 0 i).toFinset:=run.1 ▸ Finset.mem_singleton_self _
      exact h.1.2 (List.mem_toFinset.mp hm)
    apply node_sound (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
    · intro a ha
      exact decode_faithful _ _ _ _ _ ready.2.1 _ ((selectLive_sub _ _).subset ha)
    · intro p hp
      obtain ⟨code,hcode,hbuild⟩:=List.mem_filterMap.mp hp
      exact materialize_sound (ready.2.2 k i hi code hcode) hbuild
    · intro tag xs hx
      simp only [links] at hx
      split at hx
      next le =>
        obtain rfl:=List.mem_singleton.mp hx
        exact variant_ok (ih (k-1) (by omega) (fun l hl=>good l (by omega)) _ le) _
      next=>simp at hx
def QZ (cuts:List Nat) (selectors:Nat→Nat→List (Nat×Nat)) (g:Atlas) :=
  ∀ k ≤ top g,∀ i < count g k,QC cuts selectors g k i=true
lemma RF {cuts selectors g p n} (ready:Qm cuts selectors g p n)
    (complete:QZ cuts selectors g)
    (atRoot:vals g (top g) 0=roots g) (row:0 < count g (top g))
    (xs:List (Sig×Row×Row)) (pr:proper (target g))
    (test:checkEssential (target g) (roots g) xs=true) (names:xs.map Prod.fst=roots g) :
    Lower true (roots g) (target g) (top g+1):=by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [←atRoot]
    exact RD ready _ complete 0 row
end PEqualNP.Outside.L_meta_48825.ToolchainStatic
namespace PEqualNP.Outside.L_meta_48825.ToolchainStatic
open PEqualNP.Outside.L_meta_48825 PEqualNP.Outside.L_meta_48825.Model
theorem RX {cuts:List Nat} {selectors:Nat→Nat→List (Nat×Nat)}
    {g:Atlas} {r s:Fin 152→Row}
    (pairs:properPairs (target g) r s)
    (faith:∀ a ∈ first g,faithful r s a)
    (within:∀ k i,i < count g k→∀ c ∈ selectors k i,c.1 < cuts.length)
    (slices:∀ j ∈ cuts,Slice true (roots g) (target g) (QL j) (Q0 j)) :
    Qm cuts selectors g r s:=by
  refine ⟨pairs,faith,?_⟩
  intro k i hi c hc
  have idx:=within k i hi c hc
  apply slices
  rw [List.getD_eq_getElem cuts 0 idx]
  exact List.getElem_mem idx
end PEqualNP.Outside.L_meta_48825.ToolchainStatic
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model ToolchainStatic
def SY:Nat→Nat
  | 0=>0x34806ea6faa6208d8cdf543431514fe98a20358b5d53084695fea63880d197f5453019b8b62928232adfd434806362faa7208c1d5f54f1017d6fe20a602eb17d538845c53fe42980b5b5e540211665fe98e802c67fe524c4575bfc42980aac7f109311514fe28a60294f3f5448451cffca88809f4dfd413100c00008200162094867134aff4212d7fd30123afc210cbafd3111a9ff200d5aff10110afd201079ff40046bfd420fdafe41099cfd410f3afe210b8afd32099cff210e9afc420dfafd40099cfe420d5afd100cbafe310c29fc410b8afe320af9ff430a5afd43099cff41099cfd2104b97c11d3f8600859f81020001d2210821080004f2ca20e4000012eb288518804b20004400210000bf2a0420203bc421042107baa62104117b108210802fa208420f257e529040003f4839003e25f1502107b1ee2146201857e5190800037c84208088fe540410792bf288840001de428c400037885208098fe1072000c2bf29082e248000e13f8840b33f8820e13fc840d2ff0400c4fb8620b33fc820a31f64008d7f84207d1bc620146f80002766114c200c50000bf2984000017e500c80002fca41801e1770c8300393be2984006c7f83008000b2bf0c80923f0c006abf080028dfa1500009ba8a869000004bd4943440018b92649824000011f535091000c2f090a408800004ed4143484030ba2629822001c5c5324c5210800999000898ef0000514c600017e829000616e98a6000c5ea42880098dea1a4002437a84880041769924000017e849800005fa1a4000017e848800005fa0a600085f2609000717c9022000017e809080517c9822000017e86880088dea1a4202037a868800716e992620185da429000005fa1a4200017e8098805176992420105ea628800316e9926000017e829900005fa026400017e849880217a98a42280004fa600009f4c40013e9080027d200004fa640009f4400009e0000f1c525098000004714a0a30620030800000ae420400002dd05200000b541cc80002710d200000b5410800002750c1000009e438840002b50b3100009e430400002750e210000ae420c00002790c200000e5210840002bd091000009f434800002dd05300000b6410800002b50a310000b6410c00002790f2100009c434400002750f210000cd320c80002b508100000b6418c80002750c200000b641cc80002b109100000ac424c0000354c43100009f434400002d504300000ad420c00002b90a310000ae42cc40002d105200000b5418c80002bd09300000b4414c03001050280c0001f0840003f9880007f210000fc600001f4c00003f1000007f200000fc200001fcc00003e8800007c320000fa420001f4c80003f1900007f320000fc620001f0c00003e0800007d200000f8620001f0800003e9880007f100000fc420000f00007
  | 1=>0x849900004fec0a8c640001baa88a2980088dbec6aa2607c8376b0464908088ebec6a9a2076e377b12a2981f29dbac620a6076e33fb2a42980080ebea6992807c83b7a94a4981f20edaa690e4002433eb1ea0909f114fcca20a607c233eb06a6a09ef94fccba126077053e32a829800004fec0a8e8602033f32c64881ee95dac52a2600001b7196a0909db8e7aa82a26078c3b6216a0991db8d7ec8a8a607b293eb2ca2981db8cfecaa0a607ae55eb24a4981ea1d7cc9a92607a275e32242980088dbec6a926002633fb1aa01080004fec6a8e8000013fb0aa7900088cfeca98e8079c77ab0884881e525f2c010a6076e377310829800004fec6a88840223bbb0aa6881e39ef2c6a808278c33eb2a63a00088ef6c0a9a2078677cb0084881e01cfacb10a6002435fb0286211db8ddac5aa2600263aea9a639000214fcca2126002237bb0aa6880088deac32a26277c56eb1ca8980088d7ac62128010833f32e86881de8dd8c4a826200013fb0aa1a18090df6c09928000013fb1aa12080006bec0a984277833eb1ea0a09dd15f2c0212600263f9b0262880090f5884992800185ec98a60880088dbec6a8a6000013fb0aa62100004fec0a9c8277053e32a42980090e7ea62128002237ab0ca88800004fec0a88840001bdb1aa0209db8ddac428a6076e377314a8980090cfacb1922076e35f320a298120101a014540a87224aa6a2ea719700200001c4c885863c351085d09b0004080001818b10000433b25fe2922075337d53d00e917f8a8989cdcdfd4d213938dea0e8071717f53440e06afea0a08cab7f4c9403798bea8e806df57f50484770ffea8981b52ff149313646fea12606c09ff414c0d65edea4a09a75df54e423468bea9e40682b6d52104695fec628819db774c5303329bea984228e7fe544c4abd67ca810993ddf5424231f8bfa8a603b87fd544c0c56afaa1188aeb7f085302705fe98e405233bd43d00c39f5a8421182cdfd41432865ff212605fb17d51c80bd26faa22117827fd41312e88dfa1a825c6bfc54440b6e3f8848816ab7e4c1102cd8bea8e8658b13c5448477cffa429815e4fb4cb202b48f71924055eb6e52104aad3faa6880d2bfd4c5102a1abfa9a823be7fd524c0a69fdc6490948cefd0d401dc3fe2a2602fadfe414c0a2dafaa6881432ffd093027e8bea84423b87fe544c09d66fea0991382ff8c9101514ffa8a603be7fe524c099e6faa1191303fb10932256abea804249d1bc4250091a2faa31912127f5413123d5bca808246577d53d088adefaa6211132d754c411df3fe2926043d1ed21c808566faa020906c5f542411633ff2922040b1bd431087f9efaa0210fbbfb109201f25ffa9a203d6ffc424c078a6fea6a00ef9ffd49301a32ff28a602ccbff43440770ffa82980e8ddf543421cc59eaa04238737f5
  | 2=>0x8108abf8c08423f28901200610140002d5b8286212400001c3d4d43109200000c5ec9b12a688000064f6318953440000316326c4a9a20000117dcd65109100000e1ea621264a0000043f76550544c000031c326c0a9a2000018bd906254d100000c38c9b1aa6881f20e2f5458a544c000023bbb2a228a6000019a18b6054d103e41c5ccaa108498000046f76548524c000023db82ca212620001aa10b604c9403e41c5ac9a94a498004426045586a71b50a000280186c4a28b03004801921499068f810900020006038057814586a48800000200080000828b83528f148007c18704800001800100c6059e808002809f809982001db8d7ac9a926076e3b6a90a4981de8d78c8a82620223f830a608800006bec0a988202236eb18849800006eea328a6000013fb0aa02120f1d7ac810a6010839ea1aa02104b97b6c098a607ae53eb2842980098df2c11922078c33eb2e86880098df2c1a1a207ae53eb2e849820d9ebac0a988202233fb2a63902050dd8c4a9a2076e377310a29800004fec2a846402433fb1aa1a10088df6c098a2078c3b7a9884900088df6c0a926000013fb02a6211db8d7ec890a608325b6312a6881f08cfec0a9c8402237cb04a2981f20e7aa6a0e8076e35eb20a29800005dec690e4082c73eb28849880004fccb20a607be53f32c84980080edec4a9a20820de898a60881ee94faca20a607c453f32842980090ebea6a1a4000013e32a64a02069ddcc5aa26002237ab0ca4989f20e7ea92a2600223f9b0a60880080df6c0a1a4002437db02639000004fcca212200243afa9c648800004fec6a8e4000013fb1aa0212059678c8a9a2081435e322a6881f08cfec0a9e840001bbb2a638800004faca2126002633fb1aa0208088dbac728a6002236eb1c4298000057ec6a0e8080e77631282980098ebaa698e8000c57cb04a4980088df6c0a8a6078c37db0263a01db8d7cc9292607c835eb0686a08080cfec6a848412e5eda9a608800315bac72926000013f32c42982021dbac610a6080273eb2c829800004fec2a9a207dc57cb0442981db8dd8c4a8a6078c3afa9e86881ff1ebac0a98427c233fb02a6209fd9ef2c6a80420223afa9a62881fba75a842126000013f32884988088ddac6212407ae53eb2c849800004f8caa1a4076e377b128298000067e87a82820f639fb22a6881f08cfac1a9a427e697cb0082981f81cfaca2122078676eb1884988088deac3292207dc57cb0482980088deec2a82620263eba9a628800004fec6a844276e35e322a2981f59ddac420a6002236eb1c829800006f6c6a80427c233fb02a61080004fec0a9c427d077ab0884988090cfaca98e4000013fb0aa7a00088df6c0aa26000017b32c62881db8d7cc810a6077c57cb04a8980090f5a86212401083eba8a62980420fa8a298a60108376b
  | 3=>0x200018b151620c5200000c68c8a8a6210000043e751913148000029b3a0c6a884000010f5d8540c5200000a58e8b02a418800053870588544c400028e39ac22a24000018d991510c4200000ccec4a8a6210000043d7519131080000332b16a218a4000018b951620c4200000a3ee6b08a89000005347458d510800c61a000c988218120200db0020410501c0420004405c11c00037763544200000cf58454481725375510c4205c45af9903108000036f60548313c61cf1513148000033e63151205c04bb5883148000027f61548305bd3dd5453108000027d658c7200000cf9523108000037663544205674dd18d510816ecb3e62151315914db581520c56e4abc644c72001119f5963108000033c54cc52000629f59431c800002be640c62040b2cf9513108000027e658c5200111dd5473108000027f654c7205b72af990314816d0f7563544205b13c7153324c404476d52484300000db981520c40002ed620c7205ad4cf15031480f1873d60151315a949f9943148000033e54cc4205a54af1913108168167d650c42000009fd95210c0f1873d631512059d39fd953108166173e540c4200000cf980544c5654eb864482100131bbd893188164536c60548310111db549218400002bc644c6200131ddd443148163ca7c654c52058b4bb5883108004c77751cc5200000dd546310800002be640c72000009fd89510c000033d621513100009f5973284161d27d65484303c61af1913148025caf561cc9211a32cf9845448004c6ed620c6200972dd545210c01ec6ef624c4205852cf15231480241bde07e991904c0000008440190290000000480160527ca818abdb4f952325328bea9420af07ff31880038bfc63902ba25754c2156f5ff98a40ad69ff3248534a6faa3992b3a5d5442055f8bea8e60ab69fd21841555bfe62102a82ff8c4200146fe90860a8f37d528c150d3fc631029f2cf9502053a4ff98e40a6517f514814a66faa21824aa5794c214a69bea9060a4a979500854817f8a690a8e27f4c5205175fe28242a22d3c5448142da7ca9882444df547205065fe98c408eb1fd31081401bf2410827b55f548104f33b6a90629d717d528c53997f86390270aff4c7204db6ff18a409a537f524c53356bca6102642ffcca104beabea9442970d3c544c52d12f4a010a57ad754c204a69bea8864942b76510812662faa418a3ac7f0c5204954b729062922979500c52226faa210240bcf1513047d4bd280628eb1fc310811c8ffca690a36377cc9314666fe18c408c67fe5048517967ca810dce0301ed80108abf8410f67fc410f67f48108abfc850b23f8c508abfcc91567fcc508abf88508abf0411567f4c508abf4c908abf8c911a3fcc10f67f881139ff0c50b23f08108abf44111a3f0c90f67f08508abf4850d27f0c108abf4c10b23fc
  | 4=>0x120189618086000199589510c4200000a5ce8302a418800043e761513148000029db82c42a26
  | _=>0
def SH:Nat→Nat
  | 0=>0x4424124100a008451091110925208c241a7fc01fff87ffffe01fc7f003ff1ffff98c3c7f0a842a132122a00b060a8248a82442d03311c5f83f1ff07ff1fe1f1e3f8e03f8fc0ff87333cf8618383060e1c38738e38f1c73c01041db7600ffffffffff000007fffffffffff80001ffff006586362c58d12076e69a6cc043271e31f680f0ffffc00000fffc07ffffffe00007ff81ff80f81515250a14889244955408134a34d929a02daef8003ffffffffffffffc001fffffffffe07fff40418285262449214b0152aaa482a4d40dd85d07ffffff80ffffffff03fffffc07ffff1ff8ff492a96530a623893c02cb685a1a96c727c43c3ffe03fc07ffe03ffc0fff01f83ffe07efc47c7f0e1c7860f870e1c3ee38e38f8061c30ff7800fffffffff00000003ffffffffe000000fffc008c9927458e448903b99a6980c1c79b08f683b0fffff8000fffffe03fffffc001ffffc0ff83f8420584214922449224555026a53454a4a8556efffe07fffffffffffffff03ffffffffff87fff29d01250a49121c9132c055552ab221a45aec5ff01fffffffff01ffffc0fffffffe03fc7ffc7e852894a6388e2448f00b2cb30590e791be21b00fffff80ff80fffff03ffff01f81fff3fe23f00000000000000000000000006000aa4400a80fffffffffffffffffffffffffbffe03ffc0fc000000000000000000000000009014052020428fffffffffffffffffffffffff7fc1f3f83ec3c00000000000000000000000010882108210112ffffffffffffffffffffffffefe39cf87bd33300000000000000000000000020448401108045ffffffffffffffffffffffffdfd273c777b0cf00000000000000000000000e211ab49304cf40fffffffffffffffffffffff3ffe03fffc00fe000000000000000000000001101502242248c0affffffffffffffffffffffeffe1fffe03ffe1f000000000000000000000020940049089220b4ffffffffffffffffffffffdff9ff3f1fff09fc000000000000000000000044742918258a6391ffffffffffffffffffffffbbc79cf8fc38f7930000000000000000000000078486ad24c24dc0fffffffffffffffffffffff8fff80fffe00fe000000000000000000000001942d41a90932b18ffffffffffffffffffffffe6ff07cff81f8f1c00000000000000000000002a264a4642496692ffffffffffffffffffffffd5f8e73fc71c7e9300000000000000000000004010000009040025ffffffffffffffffffffffbff7fffe3ffff1ff00000000000000000000000000000000001828ffffffffffffffffffffffffffffffffffefbc00000000000000000000000000000000002412ffffffffffffffffffffffffffffffffffdf7300000000000000000000000000000000004205ffffffffffffffffffffffffffffffffffbecf
  | 1=>0x118c3038e72712772724e92000603186f7e000fffffc000000007ffffffff800000007fff000814b2a248480c94cd492000692580865a80f40e00003fffff8007fffff0007fffe0007f80fe0884211104094802a8800848448112943050c0a1fffc3fff807fffff800ffc7fc01ffff078e1f4424808a1202009002485211212494104250b41ff03fff07fffc7807f8fe3fe3fffe00c679fc42a188463109440141c1304b048c44b018b391fe0fffc0ffc7e387c7c7f1ff1f81c1f839f7931911898033b12649b93934938004c089bf6000fffffffc00000001ffffffffc0000001fff00084814d122228012564a480022926a041700d40ffe00003fffff801ffffc0003ffff801f80fe015c864c9190c9502d6402a41348234e4c68e18001ffe03ffc007f1ffc03fe03fc007f1c78e1c40040000800008000002010802100200001086fe1ff1fffc3fc7ffc03e3f1ffe3f07fe24799f2842a044489442100a1058249048512c09c231e1fe0fe3c3fe3f8e3e31f8fc31f8ff0e1bc6734630100c670989989d2649c200030185eab000ffffff00000001ffffffffff80000007fff000052c988a44806556529001206492c047500b60800000fffffe01fffff800007ffff007f00ff0218a064110e442652001a4385a40a832054e8c7fffe0fff801f1ffe007fffc7fe00e060fcf8c1012
  | _=>0
def cfAPoolCodes:Nat→Nat
  | 0=>0x80b70e1828406080801420305480503708080272e14203040400a0a11b85080c121105c1820200401002840606085170e1420304040170e1018202004170e1018202004170e14203040400a105c38406080802e1c28406080801420b870a1018202003c3058130560241830402b04a606000121b0090d50345c10c1000c0c12304c1a230424182c11828402101820806305c0203828c14009c001803c0170060a0c102c0241e0070b0080e002430405305681828202182830a0283408080e0c01c1820200485281018202800080c142010e1829406080b0002430546480a0001829406080a00020305681018202400080a1018202800070c15a040608090001c98304044860a0c12010182a00e192b406858091019294080c10160004860a5010140002b40605826088c0a000203860a5010160004880c95a04060809000182a406080a000203860a9018202400090ed018222c0406481018202400070c1420202800080e14203044408008048001218294084d101101828100203860a0c1010058a0426040080a9020304040090e15a0344858074a54a0406090000e94a8406090000ad010160203940820305281018202c00092c9420304044060a5022224800060a50182401828304804060a1018120003860a901820240007080c10012182a40608090001caa4080c121101c305681010120004060a0c92140003860a901820200407200038568048090e14a0406881016000294080c101001c29402c04a62a0c1014000385681018202400070c1018202400080c14a040688885080c101200039506090a000502014000305080c1200020314080c101400018240182a0121c2b4080d102024000668080b00e1829406080a0001c294080c1016000485481018202400080e080b0101ca04028000140244064ad0121601828406080070c5020304040080e1829406080a0001828402800080c14a03040400706090080ed010120203050800383041018202800080e18284060808402800070cd01a242c04060a182a4080c10120004870a5020304048000c1420304040080e18294080809000243860a5020202004870c14a0406080801220294080c101001c305281018202400080c14a0406080900020385281018202400091018294080c10100203860a5020304040080e182840608090001c294080c10120004870c1420304048001220284060809000244060a101820240009101c30528101820240004001c305080c11102004070c14203040400412083830a100800a142090c14a0406080800e54a0324040090e1098222403860a1018202400091054a0324040090e18294080c10120004070a109822240a800a100a506084070a5020304440802a1420304440800e18294080c11102002840608080020c0020404080060418004001820608080
  | 1=>0x57070400b0d14202cf14200af04005481620b0cdd0800b1210686060070c080060b121070c080800e180090c0e08086060374a101070d9e284041c301000600b0c1010a10182a406202006e14182149c202025428404dc1a10020386080c101000d081002938508080270a1010014203860a0c10100201010024303420050508044070c1420202005370e182030404037060808a0a101824e5c281100c8810020b86460500a10181014020b850601b9506080801421b870c142020201b8404dc3860a0c101005c1820200b8508040270a1010100283860a101820201b8406840080a1008014203860a1018202005170c152226e0c1006e141a10021b870c101820201b8304840370e182030404037080c137080
  | _=>0
def Ry:Nat→Nat
  | 0=>0xc84000000041
  | 1=>0x10c8040072005
  | 2=>0x10c8410a03a
  | 3=>0x10c841a203b
  | 4=>0x1500c8423a19d
  | 5=>0x150c842f819f
  | 6=>0x150c8403b61a0
  | 7=>0x150c0844741a2
  | 8=>0x1410c845321a4
  | _=>0
def S0:Nat→Nat→Nat
  | 0,3=>0x9880800001301
  | 1,5=>0x140808000a1401
  | 1,4=>0x188a84800149f18
  | 1,3=>0x4d230a0019f2a27
  | 2,3=>0x5180808050e1401
  | 3,6=>0x522880805189401
  | 3,5=>0x580181805231f06
  | 3,4=>0x7d0a8980584aa1c
  | 3,3=>0x8d4182008003508
  | 4,7=>0x8e4880808da1501
  | 4,6=>0x915101008e52003
  | 4,5=>0x998182009172b06
  | 4,4=>0x9b90808099e3601
  | 5,7=>0x9c4080809b99501
  | 5,6=>0xa54a03009c4a009
  | 5,5=>0xbce28580a60ab11
  | 5,4=>0xc3a90380be9b603
  | 6,7=>0xc4c08080c419501
  | 6,6=>0xc5c88080c4ca001
  | 7,8=>0xc6788080c5d1501
  | 7,7=>0xdf828800c682019
  | 7,6=>0x178839680e202b70
  | 7,5=>0x2c2fc2601825b6be
  | 7,4=>0x2fc928502d5fc113
  | 8,8=>0x2fec88082fe21501
  | 8,7=>0x316d28482fed2018
  | 8,6=>0x36a330e03183ab3d
  | 8,5=>0x3db7310036f73640
  | 8,4=>0x4080a8503e174113
  | _,_=>0
def Q5:Nat→List Nat
  | 3=>[126,166,187,195]
  | 4=>[10,26,38,49,52,53,121,181,195]
  | 5=>[16,18,34,46,52,54,58,81,122,181]
  | 6=>[3,6,10,11,15,18,19,65,98]
  | 7=>[5,21,38,39,42,46,47,133,146,181]
  | 8=>[13,15,29,41,49,51,58,59,98,126,152,166]
  | _=>[]
def QJ (a k i:Nat):List (Nat×Nat) :=
  if k<9 then
    let m:=S0 a k
    let w:=(m >>> 8) % 128
    let v:=packedAt SY ((m >>> 15) % 1048576+i*w) w >>> (w-16)
    (List.range (v%16)).map fun j =>
      let c:=packedAt cfAPoolCodes (7*(v/16+j)) 7
      (c%16,c/16)
  else []
def QM (a:Nat):=Ry a % 512
def QV (a side v:Nat):Bits :=
  let index:=(Ry a >>> (26+4*v)) % 16
  if index=0 then 0 else BitVec.ofNat 152
    (packedAt SH ((Ry a >>> 9) % 131072 + (index-1)*304 + side*152) 152)
def cfAN (a k:Nat):=S0 a k % 256
def cfAR (a k i:Nat) :=
  let m:=S0 a k
  let w:=(m >>> 8) % 128
  packedAt SY ((m >>> 15) % 1048576 + i*w) w % 2^(w-16)
def cfAI (a k h:Nat) :=
  let m:=S0 a k
  let b:=(m >>> 35) % 256
  let w:=(m >>> 43) % 16
  2*((h/b+packedAt SY ((m >>> 47) + (h%b)*w) w) % cfAN a k)
def QF (a:Nat):Atlas :=
  ⟨Q0 (QM a)-1,rawDecor (S5 (QM a)) (QV a 0) (QV a 1),
    Q2 (QM a),cfAN a,cfAR a,(fun _ _=>0),cfAI a⟩
def Sm (a:Nat):Bool :=
  (List.range 9).all fun k=>(List.range (count (QF a) k)).all fun i =>
    (QJ a k i).all fun c=>decide (c.1 < (Q5 a).length)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem Ro (a:Fin 9):Sm a.val=true:=by
  fin_cases a <;> decide +kernel
theorem Sr (a:Fin 9):top (QF a.val)<9:=by
  fin_cases a <;> decide +kernel
noncomputable def RK (a k i:Nat):Bool :=
  if i<count (QF a) k then QC (Q5 a) (QJ a) (QF a) k i else true
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem SX (a:Fin 9) (k:Fin 9)
    (b:Fin ((count (QF a.val) k.val+3)/4)) :
    segment (RK a.val k.val) (b.val*4) 4=true:=by
  fin_cases a <;> fin_cases k <;> fin_cases b <;> decide +kernel
theorem Rz (a:Fin 9):QZ (Q5 a.val) (QJ a.val) (QF a.val):=by
  intro k hk i hi
  have kt:=Sr a
  let kk:Fin 9:=⟨k,by omega⟩
  let bb:Fin ((count (QF a.val) k+3)/4):=⟨i/4,by omega⟩
  have h:=segmentRange (SX a kk bb) i (by dsimp [bb]; omega) (by dsimp [bb]; omega)
  simpa only [RK,kk,if_pos hi] using h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem A4 (a:Fin 9) :
    let g:=QF a.val
    let j:=QM a.val
    (((((((properPairs (target g) (asRow (QV a.val 0)) (asRow (QV a.val 1)) ∧
      vals g (top g) 0=roots g) ∧ 0 < count g (top g)) ∧ properB (target g)=true) ∧
      checkEssential (target g) (roots g) (QD j)=true) ∧
      (QD j).map Prod.fst=roots g) ∧ top g+1=Q0 j) ∧ roots g=Q1 j):=by
  unfold properPairs
  fin_cases a <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem QG (a:Fin 9)
    (certificate:QZ (Q5 a.val) (QJ a.val) (QF a.val))
    (slices:∀ j ∈ Q5 a.val,Slice true (roots (QF a.val))
      (target (QF a.val)) (QL j) (Q0 j)) :
    Lower true (Q1 (QM a.val)) (Q2 (QM a.val)) (Q0 (QM a.val)):=by
  rcases A4 a with ⟨⟨⟨⟨⟨⟨⟨hp,hr⟩,hn⟩,hpr⟩,he⟩,hname⟩,hbound⟩,hroots⟩
  have ready:Qm (Q5 a.val) (QJ a.val) (QF a.val)
      (asRow (QV a.val 0)) (asRow (QV a.val 1)):=by
    apply RX hp (raw_faithful _ _ _) ?_ slices
    intro k i hi c hc
    by_cases hk:k<9
    · have h1:=List.all_eq_true.mp (Ro a) k (List.mem_range.mpr hk)
      have h2:=List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
      exact of_decide_eq_true (List.all_eq_true.mp h2 c hc)
    · have h0:k≠0:=by omega
      have h1:k≠1:=by omega
      have h2:k≠2:=by omega
      have h3:k≠3:=by omega
      have h4:k≠4:=by omega
      have h5:k≠5:=by omega
      have h6:k≠6:=by omega
      have h7:k≠7:=by omega
      have h8:k≠8:=by omega
      fin_cases a <;> simp [QF,count,cfAN,S0,h0,h1,h2,h3,h4,h5,h6,h7,h8] at hi
  have low:Lower true (roots (QF a.val)) (target (QF a.val)) (top (QF a.val)+1) :=
    RF ready certificate hr hn (QD (QM a.val))
    (proper_of _ hpr) he hname
  rw [←hroots,←hbound]
  exact low
def A0 (j:Nat):Prop:=Lower true (Q1 j) (Q2 j) (Q0 j)
theorem A1 (a:Fin 9) (j:Nat) (eq:QM a.val=j)
    (certificate:QZ (Q5 a.val) (QJ a.val) (QF a.val))
    (slices:∀ c ∈ Q5 a.val,Slice true (roots (QF a.val))
      (target (QF a.val)) (QL c) (Q0 c)) :
    A0 j:=by
  subst j
  exact QG a certificate slices
theorem A2 (i:Fin 35) (p c:Nat) (hp:QN i.val=p) (hc:QX i.val=c)
    (low:A0 c):A0 p:=by
  subst p
  subst c
  exact Q7 i low
theorem A3 (i:Fin 20) (p c:Nat) (hp:QO i.val=p) (hc:QY i.val=c)
    (low:A0 c):A0 p:=by
  subst p
  subst c
  exact QE i low
theorem Q4:A0 65:=by
  refine A1 ⟨0,by decide⟩ 65 (by decide +kernel) (Rz ⟨0,by decide⟩) ?_
  intro j hj
  simp [Q5] at hj
theorem Qa:A0 81:=A3 ⟨3,by decide⟩ 81 65 (by decide +kernel) (by decide +kernel) Q4
theorem Sk:A0 1:=A2 ⟨0,by decide⟩ 1 81 (by decide +kernel) (by decide +kernel) Qa
theorem S3:A0 3:=A2 ⟨1,by decide⟩ 3 65 (by decide +kernel) (by decide +kernel) Q4
theorem Qn:A0 5:=by
  refine A1 ⟨1,by decide⟩ 5 (by decide +kernel) (Rz ⟨1,by decide⟩) ?_
  intro j hj
  simp [Q5] at hj
theorem RP:A0 6:=A2 ⟨2,by decide⟩ 6 65 (by decide +kernel) (by decide +kernel) Q4
theorem Qc:A0 119:=A3 ⟨5,by decide⟩ 119 65 (by decide +kernel) (by decide +kernel) Q4
theorem Sl:A0 9:=A2 ⟨3,by decide⟩ 9 119 (by decide +kernel) (by decide +kernel) Qc
theorem QS:A0 121:=A3 ⟨6,by decide⟩ 121 65 (by decide +kernel) (by decide +kernel) Q4
theorem Qx:A0 10:=A2 ⟨4,by decide⟩ 10 121 (by decide +kernel) (by decide +kernel) QS
theorem QT:A0 122:=A3 ⟨7,by decide⟩ 122 65 (by decide +kernel) (by decide +kernel) Q4
theorem RZ:A0 11:=A2 ⟨5,by decide⟩ 11 122 (by decide +kernel) (by decide +kernel) QT
theorem Qd:A0 126:=A3 ⟨8,by decide⟩ 126 65 (by decide +kernel) (by decide +kernel) Q4
theorem Ra:A0 13:=A2 ⟨6,by decide⟩ 13 126 (by decide +kernel) (by decide +kernel) Qd
theorem Qb:A0 98:=A3 ⟨4,by decide⟩ 98 65 (by decide +kernel) (by decide +kernel) Q4
theorem Qy:A0 15:=A2 ⟨7,by decide⟩ 15 98 (by decide +kernel) (by decide +kernel) Qb
theorem Rb:A0 16:=A2 ⟨8,by decide⟩ 16 81 (by decide +kernel) (by decide +kernel) Qa
theorem SQ:A0 17:=A2 ⟨9,by decide⟩ 17 119 (by decide +kernel) (by decide +kernel) Qc
theorem Qz:A0 18:=A2 ⟨10,by decide⟩ 18 122 (by decide +kernel) (by decide +kernel) QT
theorem Rc:A0 19:=A2 ⟨11,by decide⟩ 19 121 (by decide +kernel) (by decide +kernel) QS
theorem QU:A0 133:=A3 ⟨9,by decide⟩ 133 65 (by decide +kernel) (by decide +kernel) Q4
theorem R0:A0 21:=A2 ⟨12,by decide⟩ 21 133 (by decide +kernel) (by decide +kernel) QU
theorem SR:A0 22:=A2 ⟨13,by decide⟩ 22 65 (by decide +kernel) (by decide +kernel) Q4
theorem SS:A0 25:=A2 ⟨14,by decide⟩ 25 133 (by decide +kernel) (by decide +kernel) QU
theorem Rd:A0 26:=A3 ⟨0,by decide⟩ 26 5 (by decide +kernel) (by decide +kernel) Qn
theorem Qf:A0 152:=A3 ⟨12,by decide⟩ 152 65 (by decide +kernel) (by decide +kernel) Q4
theorem Re:A0 29:=A2 ⟨15,by decide⟩ 29 152 (by decide +kernel) (by decide +kernel) Qf
theorem Rf:A0 30:=A3 ⟨1,by decide⟩ 30 5 (by decide +kernel) (by decide +kernel) Qn
theorem Qe:A0 146:=A3 ⟨10,by decide⟩ 146 65 (by decide +kernel) (by decide +kernel) Q4
theorem ST:A0 33:=A2 ⟨16,by decide⟩ 33 146 (by decide +kernel) (by decide +kernel) Qe
theorem Rg:A0 34:=A2 ⟨17,by decide⟩ 34 81 (by decide +kernel) (by decide +kernel) Qa
theorem Qp:A0 148:=A3 ⟨11,by decide⟩ 148 65 (by decide +kernel) (by decide +kernel) Q4
theorem SU:A0 35:=A2 ⟨18,by decide⟩ 35 148 (by decide +kernel) (by decide +kernel) Qp
theorem QI:A0 181:=A3 ⟨14,by decide⟩ 181 65 (by decide +kernel) (by decide +kernel) Q4
theorem R1:A0 38:=A2 ⟨19,by decide⟩ 38 181 (by decide +kernel) (by decide +kernel) QI
theorem Rh:A0 39:=A2 ⟨20,by decide⟩ 39 133 (by decide +kernel) (by decide +kernel) QU
theorem Ri:A0 41:=A2 ⟨21,by decide⟩ 41 98 (by decide +kernel) (by decide +kernel) Qb
theorem Rj:A0 42:=A3 ⟨2,by decide⟩ 42 5 (by decide +kernel) (by decide +kernel) Qn
theorem SV:A0 45:=A2 ⟨22,by decide⟩ 45 148 (by decide +kernel) (by decide +kernel) Qp
theorem R2:A0 46:=A2 ⟨23,by decide⟩ 46 181 (by decide +kernel) (by decide +kernel) QI
theorem Rk:A0 47:=A2 ⟨24,by decide⟩ 47 146 (by decide +kernel) (by decide +kernel) Qe
theorem Qg:A0 195:=A3 ⟨16,by decide⟩ 195 65 (by decide +kernel) (by decide +kernel) Q4
theorem R3:A0 49:=A2 ⟨25,by decide⟩ 49 195 (by decide +kernel) (by decide +kernel) Qg
theorem Rl:A0 51:=A2 ⟨26,by decide⟩ 51 152 (by decide +kernel) (by decide +kernel) Qf
theorem R4:A0 52:=A2 ⟨27,by decide⟩ 52 181 (by decide +kernel) (by decide +kernel) QI
theorem Rm:A0 53:=A2 ⟨28,by decide⟩ 53 121 (by decide +kernel) (by decide +kernel) QS
theorem Rn:A0 54:=A2 ⟨29,by decide⟩ 54 122 (by decide +kernel) (by decide +kernel) QT
theorem SW:A0 55:=A2 ⟨30,by decide⟩ 55 119 (by decide +kernel) (by decide +kernel) Qc
theorem R5:A0 58:=by
  refine A1 ⟨2,by decide⟩ 58 (by decide +kernel) (Rz ⟨2,by decide⟩) ?_
  intro j hj
  simp [Q5] at hj
theorem Qq:A0 166:=A3 ⟨13,by decide⟩ 166 65 (by decide +kernel) (by decide +kernel) Q4
theorem RG:A0 187:=A3 ⟨15,by decide⟩ 187 65 (by decide +kernel) (by decide +kernel) Q4
theorem R6:A0 59:=by
  refine A1 ⟨3,by decide⟩ 59 (by decide +kernel) (Rz ⟨3,by decide⟩) ?_
  intro j hj
  have hr:=(A4 ⟨3,by decide⟩).2
  rw [hr]
  change Slice true (Q1 (QM 3)) (Q2 (QM 3)) (QL j) (Q0 j)
  simp only [Q5,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact Q3 126 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qd
  · exact Q3 166 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qq
  · exact Q3 187 (by decide +kernel) (by decide +kernel) (by decide +kernel) RG
  · exact Q3 195 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qg
theorem RH:A0 413:=by
  refine A1 ⟨4,by decide⟩ 413 (by decide +kernel) (Rz ⟨4,by decide⟩) ?_
  intro j hj
  have hr:=(A4 ⟨4,by decide⟩).2
  rw [hr]
  change Slice true (Q1 (QM 4)) (Q2 (QM 4)) (QL j) (Q0 j)
  simp only [Q5,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q3 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qx
  · exact Q3 26 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rd
  · exact Q3 38 (by decide +kernel) (by decide +kernel) (by decide +kernel) R1
  · exact Q3 49 (by decide +kernel) (by decide +kernel) (by decide +kernel) R3
  · exact Q3 52 (by decide +kernel) (by decide +kernel) (by decide +kernel) R4
  · exact Q3 53 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rm
  · exact Q3 121 (by decide +kernel) (by decide +kernel) (by decide +kernel) QS
  · exact Q3 181 (by decide +kernel) (by decide +kernel) (by decide +kernel) QI
  · exact Q3 195 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qg
theorem S8:A0 410:=A3 ⟨17,by decide⟩ 410 413 (by decide +kernel) (by decide +kernel) RH
theorem S9:A0 411:=A2 ⟨31,by decide⟩ 411 21 (by decide +kernel) (by decide +kernel) R0
theorem SA:A0 412:=A2 ⟨32,by decide⟩ 412 6 (by decide +kernel) (by decide +kernel) RP
theorem SB:A0 414:=A2 ⟨33,by decide⟩ 414 30 (by decide +kernel) (by decide +kernel) Rf
theorem SC:A0 415:=by
  refine A1 ⟨5,by decide⟩ 415 (by decide +kernel) (Rz ⟨5,by decide⟩) ?_
  intro j hj
  have hr:=(A4 ⟨5,by decide⟩).2
  rw [hr]
  change Slice true (Q1 (QM 5)) (Q2 (QM 5)) (QL j) (Q0 j)
  simp only [Q5,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q3 16 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rb
  · exact Q3 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qz
  · exact Q3 34 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rg
  · exact Q3 46 (by decide +kernel) (by decide +kernel) (by decide +kernel) R2
  · exact Q3 52 (by decide +kernel) (by decide +kernel) (by decide +kernel) R4
  · exact Q3 54 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rn
  · exact Q3 58 (by decide +kernel) (by decide +kernel) (by decide +kernel) R5
  · exact Q3 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qa
  · exact Q3 122 (by decide +kernel) (by decide +kernel) (by decide +kernel) QT
  · exact Q3 181 (by decide +kernel) (by decide +kernel) (by decide +kernel) QI
theorem RI:A0 416:=by
  refine A1 ⟨6,by decide⟩ 416 (by decide +kernel) (Rz ⟨6,by decide⟩) ?_
  intro j hj
  have hr:=(A4 ⟨6,by decide⟩).2
  rw [hr]
  change Slice true (Q1 (QM 6)) (Q2 (QM 6)) (QL j) (Q0 j)
  simp only [Q5,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) S3
  · exact Q3 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) RP
  · exact Q3 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qx
  · exact Q3 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) RZ
  · exact Q3 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qy
  · exact Q3 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qz
  · exact Q3 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rc
  · exact Q3 65 (by decide +kernel) (by decide +kernel) (by decide +kernel) Q4
  · exact Q3 98 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qb
theorem RJ:A0 418:=by
  refine A1 ⟨7,by decide⟩ 418 (by decide +kernel) (Rz ⟨7,by decide⟩) ?_
  intro j hj
  have hr:=(A4 ⟨7,by decide⟩).2
  rw [hr]
  change Slice true (Q1 (QM 7)) (Q2 (QM 7)) (QL j) (Q0 j)
  simp only [Q5,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q3 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qn
  · exact Q3 21 (by decide +kernel) (by decide +kernel) (by decide +kernel) R0
  · exact Q3 38 (by decide +kernel) (by decide +kernel) (by decide +kernel) R1
  · exact Q3 39 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rh
  · exact Q3 42 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rj
  · exact Q3 46 (by decide +kernel) (by decide +kernel) (by decide +kernel) R2
  · exact Q3 47 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rk
  · exact Q3 133 (by decide +kernel) (by decide +kernel) (by decide +kernel) QU
  · exact Q3 146 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qe
  · exact Q3 181 (by decide +kernel) (by decide +kernel) (by decide +kernel) QI
theorem SD:A0 417:=A3 ⟨19,by decide⟩ 417 418 (by decide +kernel) (by decide +kernel) RJ
theorem SE:A0 419:=A3 ⟨18,by decide⟩ 419 416 (by decide +kernel) (by decide +kernel) RI
theorem SF:A0 420:=by
  refine A1 ⟨8,by decide⟩ 420 (by decide +kernel) (Rz ⟨8,by decide⟩) ?_
  intro j hj
  have hr:=(A4 ⟨8,by decide⟩).2
  rw [hr]
  change Slice true (Q1 (QM 8)) (Q2 (QM 8)) (QL j) (Q0 j)
  simp only [Q5,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q3 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) Ra
  · exact Q3 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qy
  · exact Q3 29 (by decide +kernel) (by decide +kernel) (by decide +kernel) Re
  · exact Q3 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) Ri
  · exact Q3 49 (by decide +kernel) (by decide +kernel) (by decide +kernel) R3
  · exact Q3 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) Rl
  · exact Q3 58 (by decide +kernel) (by decide +kernel) (by decide +kernel) R5
  · exact Q3 59 (by decide +kernel) (by decide +kernel) (by decide +kernel) R6
  · exact Q3 98 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qb
  · exact Q3 126 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qd
  · exact Q3 152 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qf
  · exact Q3 166 (by decide +kernel) (by decide +kernel) (by decide +kernel) Qq
theorem SG:A0 421:=A2 ⟨34,by decide⟩ 421 59 (by decide +kernel) (by decide +kernel) R6
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem R8 (j:Fin 422):RQ j.val=false→j.val ∈ [1,3,5,6,9,10,11,13,15,16,17,18,19,21,22,25,26,29,30,33,34,35,38,39,41,42,45,46,47,49,51,52,53,54,55,58,59,65,81,98,119,121,122,126,133,146,148,152,166,181,187,195,410,411,412,413,414,415,416,417,418,419,420,421]:=by
  revert j
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem SI (j:Fin 422):Lower true (Q1 j.val) (Q2 j.val) (Q0 j.val):=by
  rcases j with ⟨j,hj⟩
  by_cases hc:RQ j=true
  · exact Rp j hj hc
  have cases:=R8 ⟨j,hj⟩ (Bool.eq_false_iff.mpr hc)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Sk
  · exact S3
  · exact Qn
  · exact RP
  · exact Sl
  · exact Qx
  · exact RZ
  · exact Ra
  · exact Qy
  · exact Rb
  · exact SQ
  · exact Qz
  · exact Rc
  · exact R0
  · exact SR
  · exact SS
  · exact Rd
  · exact Re
  · exact Rf
  · exact ST
  · exact Rg
  · exact SU
  · exact R1
  · exact Rh
  · exact Ri
  · exact Rj
  · exact SV
  · exact R2
  · exact Rk
  · exact R3
  · exact Rl
  · exact R4
  · exact Rm
  · exact Rn
  · exact SW
  · exact R5
  · exact R6
  · exact Q4
  · exact Qa
  · exact Qb
  · exact Qc
  · exact QS
  · exact QT
  · exact Qd
  · exact QU
  · exact Qe
  · exact Qp
  · exact Qf
  · exact Qq
  · exact QI
  · exact RG
  · exact Qg
  · exact S8
  · exact S9
  · exact SA
  · exact RH
  · exact SB
  · exact SC
  · exact RI
  · exact SD
  · exact RJ
  · exact SE
  · exact SF
  · exact SG
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
abbrev QR:=List Sig→Nat→List (List Sig)
noncomputable def QW (ctx:NodeContext) (next:QR)
    (op:Nat) (a b:Decor) (ka kb:Bool):Bool :=
  let (cap,n,ws,cov,pools,_):=ctx
  evalMove (cap,n,ws,cov,pools,next (moveFront ws op a b ka kb))
    op a b (dbin op a b) ka kb
noncomputable def Q6 (ctx:NodeContext) (next:QR)
    (a b:Decor) (op:Nat):Bool :=
  QW ctx next op a b false false && QW ctx next op a b true false &&
    QW ctx next op a b false true && QW ctx next op a b true true
theorem Qu {ctx next a b d} (h:Q6 ctx next a b d=true)
    (ka kb:Bool):QW ctx next d a b ka kb=true:=by
  simp only [Q6,Bool.and_eq_true] at h
  cases ka <;> cases kb <;>
    first | exact h.1.1.1 | exact h.1.2 | exact h.1.1.2 | exact h.2
theorem Qr {ctx next a b op} (h:quickPair ctx a b op=true) :
    Q6 ctx next a b op=true:=by
  obtain ⟨cap,n,ws,cov,pools,links⟩:=ctx
  have one (ka kb:Bool) :
      QW (cap,n,ws,cov,pools,links) next op a b ka kb=true:=by
    exact testPair_at (quickPair_ok (c :=
      (cap,n,ws,cov,pools,next (moveFront ws op a b ka kb))) h) ka kb
  simp only [Q6,Bool.and_eq_true]
  exact ⟨⟨⟨one false false,one true false⟩,one false true⟩,one true true⟩
theorem RM {ctx next a b op}
    (h:(quickPair ctx a b op || Q6 ctx next a b op)=true) :
    Q6 ctx next a b op=true:=by
  rcases Bool.or_eq_true_iff.mp h with q | t
  · exact Qr q
  · exact t
noncomputable def Qt (ctx:NodeContext) (next:QR)
    (a:Decor) (bs:List Decor):Bool :=
  allD (fun b=>opsAll ctx.2.2.2.1.2
    (fun op=>quickPairN ctx a b op || Q6 ctx next a b op)) bs
noncomputable def QK (ctx:NodeContext) (next:QR):List Decor→Bool
  | []=>true
  | a::bs=>Qt ctx next a bs && QK ctx next bs
theorem RA {ctx next ws} (h:QK ctx next ws=true)
    {a b:Decor} (ha:a∈ws) (hb:b∈ws) (ne:a≠b) :
    (∀ d,allowed ctx.2.2.2.1.2 d→Q6 ctx next a b d=true) ∨
      (∀ d,allowed ctx.2.2.2.1.2 d→Q6 ctx next b a d=true):=by
  induction ws with
  | nil=>simp at ha
  | cons w ws ih =>
    simp only [QK,Bool.and_eq_true,Qt,allD_eq,opsAll_eq,
      quickPairN_eq,List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | haTail
    · have bm:=(List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun d hd=>RM (h.1 b bm d (opsOf_mem hd))
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun d hd=>RM (h.1 a haTail d (opsOf_mem hd))
      · exact ih h.2 haTail hbTail
theorem RB {u raw T r s ws pools next cap}
    (pairs:properPairs T r s) (faith:∀ w ∈ ws,faithful r s w)
    (nd:(ws.map Prod.fst).Nodup) (out:T ∉ ws.map Prod.fst)
    (pv:∀ p ∈ pools,ValidPool u raw T p)
    (lv:∀ child tag xs,xs ∈ next child tag →
      Impossible u T (cap-1) (List.toFinset xs))
    (checks:QK
      (cap,ws.length,ws,preCov u ws,pools,fun _=>[]) next ws=true) :
    Impossible u T cap (ws.map Prod.fst).toFinset:=by
  by_cases hc:cap=0
  · intro k hk h
    have ke:k=0:=by omega
    subst k
    generalize he:(ws.map Prod.fst).toFinset=S at h
    obtain ⟨hS,_⟩:=h
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc':0<cap:=by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩:=List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩:=List.mem_map.mp hb
  have ab:a≠b:=fun e=>ne (congrArg Prod.fst e)
  have one (a b:Decor) (d:Nat) (aa:a∈ws) (bb:b∈ws) (ne':a.1≠b.1) (ka kb:Bool)
      (pr:proper (bin d a.1 b.1)) (fr:bin d a.1 b.1 ∉ ws.map Prod.fst)
      (test:Q6
        (cap,ws.length,ws,preCov u ws,pools,fun _=>[]) next a b d=true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset:=by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun e=>ne' (congrArg Prod.fst e)) hc' pv
      (lv (moveFront ws d a b ka kb)) pr fr (Qu test ka kb)
  rcases RA checks haW hbW ab with hh | hh
  · exact one a b d haW hbW ne ka kb pro fresh (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    exact one b a (flipOp d) hbW haW (Ne.symm ne) kb ka (bin_flip hd a.1 b.1 ▸ pro)
      (bin_flip hd a.1 b.1 ▸ fresh) (hh _ (flip_flip hd).1)
def RN (ms:List Move) (g:Atlas) (k:Nat):QR :=
  fun child tag=>links g k tag ++
    (links g k (keySet (child.map (movedWord ms.reverse)))).map
      (List.map (movedWord ms.reverse))
theorem Qv {ms g k}
    (ok:autoOK (target g) ms=true)
    (prior:∀ tag xs,xs ∈ links g k tag →
      Impossible true (target g) k xs.toFinset) :
    ∀ child tag xs,xs ∈ RN ms g k child tag →
      Impossible true (target g) k xs.toFinset:=by
  intro child tag xs hx
  rcases List.mem_append.mp hx with direct | mirrored
  · exact prior tag xs direct
  · obtain ⟨ys,hy,rfl⟩:=List.mem_map.mp mirrored
    exact rotate_excluded (prior _ ys hy) ms ok
noncomputable def Q8 (ms:List Move)
    (pools:Atlas→Nat→Nat→List BoundPool) (g:Atlas) (k i:Nat):Bool :=
  let ws:=items g k i
  let vs:=ws.map Prod.fst
  decide vs.Nodup && !vs.contains (target g) &&
    QK (k,ws.length,ws,preCov true ws,pools g k i,fun _=>[])
      (RN ms g (k-1)) ws
def Qk (ms:List Move) (pools:Atlas→Nat→Nat→List BoundPool)
    (g:Atlas) (r s:Fin 152→Row):Prop :=
  properPairs (target g) r s ∧ (∀ a ∈ first g,faithful r s a) ∧
    autoOK (target g) ms=true ∧
    ∀ k i,i < count g k→∀ p ∈ pools g k i,ValidPool true (roots g) (target g) p
theorem RW {ms pools g r s} (ready:Qk ms pools g r s) (k:Nat)
    (good:∀ l ≤ k,∀ i < count g l,Q8 ms pools g l i=true) :
    ∀ i < count g k,Impossible true (target g) k (vals g k i).toFinset:=by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h:=good k (by omega) i hi
    simp only [Q8,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    by_cases hk:k=0
    · subst k
      intro n cap run
      have:n=0:=by omega
      subst n
      have hm:target g ∈ (vals g 0 i).toFinset:=run.1 ▸ Finset.mem_singleton_self _
      exact h.1.2 (List.mem_toFinset.mp hm)
    apply RB (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
    · intro a ha
      exact decode_faithful _ _ _ _ _ ready.2.1 _ ((selectLive_sub _ _).subset ha)
    · exact ready.2.2.2 k i hi
    · apply Qv ready.2.2.1
      intro tag xs hx
      simp only [links] at hx
      split at hx
      next le =>
        obtain rfl:=List.mem_singleton.mp hx
        exact variant_ok (ih (k-1) (by omega) (fun l hl=>good l (by omega)) _ le) _
      next=>simp at hx

def QP (ms:List Move) (pools:Atlas→Nat→Nat→List BoundPool)
    (g:Atlas) :=
  ∀ k ≤ top g,∀ i < count g k,Q8 ms pools g k i=true
theorem Rv {ms pools g p n} (ready:Qk ms pools g p n)
    (complete:QP ms pools g)
    (atRoot:vals g (top g) 0=roots g) (row:0 < count g (top g))
    (xs:List (Sig×Row×Row)) (pr:proper (target g))
    (test:checkEssential (target g) (roots g) xs=true) (names:xs.map Prod.fst=roots g) :
    Lower true (roots g) (target g) (top g+1):=by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [←atRoot]
    exact RW ready _ complete 0 row
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
def Qw (word:Nat→Nat) (off block width poff pw loff lw i:Nat):Nat :=
  let code:=packedAt word (off+i*width) width
  if code &&& 1=0 then code >>> 1 else
    let before:=packedAt word (poff+(i/block)*pw) pw
    packedAt word (loff+(before+(code >>> 1))*lw) lw
def SP (v:Nat):Nat :=
  if v<1 then 1 else if v<3 then 2 else if v<6 then 3 else if v<10 then 4 else
  if v<15 then 5 else if v<21 then 6 else if v<28 then 7 else if v<36 then 8 else
  if v<45 then 9 else if v<55 then 10 else if v<66 then 11 else if v<78 then 12 else
  if v<91 then 13 else if v<105 then 14 else 15
def SM (n d k p v:Nat):Nat :=
  let sh:=10*d
  let live:=p >>> sh
  let inds:=selectLive live (List.range (n+d))
  let modes:=if inds.length=k+2 then 1 else if inds.length=k+1 then 3 else 4
  let keep:=v % modes
  let op:=v/modes % 4
  let rank:=v/(modes*4)
  let b:=SP rank
  let a:=rank-b*(b-1)/2
  let ai:=inds.getD a 0
  let bi:=inds.getD b 0
  let code:=ai+16*bi+256*op
  let next:=live-(if keep &&& 1=0 then 1 <<< ai else 0)-
    (if keep &&& 2=0 then 1 <<< bi else 0)+(1 <<< (n+d))
  (p &&& ((1 <<< sh)-1)) ||| (code <<< sh) ||| (next <<< (sh+10))
def Su:Nat→Nat
  | 0=>0x0
  | _=>0
def St:Nat→Nat
  | 0=>0x29601b4090010050000446950040c30be7bf732767bb2b1363b717331baf03a77f6f6beba377e3b31f37ef0f077b233bab
  | _=>0
def Ss:Nat→Nat
  | 0=>0x9db3e37b87881dc989a7daf68dba9dd0392c91f950476d1f7308610904c50dc6a5db50a601a799d87b43318bafd23a7f3217d5895e54fae7b7d1b3763e969fe272e5c583c208bdb14bec39d71e01f36a4b4f86bedb6f0bf76a64ccdd1657a73b9ee1f1a9a644814c12e75773453726863582373ee59d355d74d4cc5cb2e8dfbfb30f8d77a9930dc1de73d3ff496fcb02502ef3129a10a5305c031b88305579b9988e6ba7d6efde0438fbedd7de64816671d89d9a1791156776a21b7f5acda4f55bbe038761c2b1a91e7b2bca9807a01bf09f6cff257385a51758779db620b5573b82dab4aaa0a9371e09f2da6c77eeee9309048fc4ee92c2f932b3198ace4e51c33db913cae5573959ae75238a1f8f87526eb33a5a7cd362c3a2ae1d86c6613c07206cf73531836ecefde38076dc8d74a30e814661e1c23cad23af7db8aab2d50c3f4bda2e9fab193bd7ecac8484809a8bd3de91898e2666ab4d74948357f58b1cee5bd6392b24b303d031d5b13ee770b11635c1f86b4c5c6bae691d99a12a5759c58959c52d357af6ddec54e39c27e849a4837afd02f80f667d563eed147d2ef5cb344982f4ed4644112b36a0059a337de7088c9b2d50f51a7045e0d123aead6187db9f03975dbe333017a73a534b05738698a1ee7eb2fd9c33b42c0f2adcc856900a5b1c22f02575235080df0c050be69bb4948a2da178c08162a697c5a909cf10607d026adbd824ae15f69c3c41d415f56faa832f581245576b266cbbc1522b36aea1ade974c506b0d3611127ba38db1f1a50d51bec2423cb1f3989299a1312c4a7520fe66b51880c465f75f72eb16fa949d3685a16892286a053edbe846b5996b2d39dd541aa196c2b4d33f25f3d2150f49334aa2d65c7bb02045b45dbe37b8b05a91ee36bba2ad69d9577bce5f5d2c6507ace5985481b4da057c90a5955270a28a2e55c3b9616ec8e2efc289b709845a98f4aaed45999afb0198725fbcce06ffb65a1c3f5d2ba2bd7851063267beadbfec7a7a153ba6825e2beb9eff18bebb8e0ad6fb30c51ca333cdc574cffb8f7296e27c4177c421d286343d590b453c7dba47b66eef0239decdf67376f735f3a31ec0798d5726d26a3d765e6eb74560653eaf0404abfcb957089ad61aac3ccf627ada63bcd9c529531c7e43330974e33dd6f6d6f4ecad90a7dcbefd40f1bbc401a74001d236dff92c714f2c58f4749033d95ef757d0b3908bfd8a083df45f71bc76d9596b18a2d4b9e8265e6bccdbb23398783a40ea3c469ac699287ff674f2dfc131f9935d97f9bac6ed38eb845f5ba5b0bee22700c59a39e1f090f67738034cf8824474e23a1d94b7af5902646f81b2f9fd60af4d54df5bf5d9d14608d9783d7bdbe35cc1d6058f1230ea0ec07fb01c88ecf938059fca2c6e9e110dd3147308733009d55cffc6f84c4427ed861d3
  | 1=>0x1a288075301058403048300300a0000a0040102587970112743b15f3109c05d8c0d005bc0007b02c000007c000221880e00855b08029fd1505428c9d7f074070480932c000341402442160b1c1c000080000435006e0000760180000332501050680000075290011447201c0e48c0f003513040d400030842700cb6d28101c00178c710bc08a84000386fcd4020141d000020003200c02060000e819dfc0715c112d8291595627c06048650e825030760ac19004650040002c0000024000130900a57c0f0640200010038580046000004b3808ab0010346101421dd506000410000824804028a600c3400000024120500b0181900813008010a000000040cc000d80a058470168c04c1600c2dbbc00005b1044000080d0f40c0b40c0e414540c00280000076018000103c0000002005000088f01078c000998d004040000d0340506c0300599007be00013004020280000009b8000000501629100090000000083e0a00a49c000243f0000100c07154061082501000004070080300009010017777e00c010118d01005015b4000b601007000000000000000000000000000000000000000000000000000fbd1b215100e10a07aab9a72a72b68d241b295a535968fd786325dd1b9aa4d189a368c429011141724752da4df111d7494dc187168693d7bfc74fcf997acfed1ea6f9cdd68bd18614667b8f17745e3ab446ef71357172fa3da29e4b67226663d396a03dad78048e9f91c81f1e3b77942e8120a44109b945493f0e2ef1c8fb3af1afa89ec34966201f34131231523716e0b132e0b092d22e8473d2e1ac9e311155eec1815e1f063b65906beedc3aa35206616f1c87557a0c0b88bcec0712392eba904b2718bbffebe6030ffb0d45a16da0ad1bb27a4de9dc1d8f2fe208b0d457eea18802d7447a56b243a711d90a304539306796f120f2a3e648b3745ff7f3d543729b6871a2ce9afd058b99868cb19f779ba1f167c2d14d6f8f89cd5fcb8dcddd1a858fd382c4127c0abd1041fab31c4ea57c8238438a0f6ccee011f77f99c0a1bc6c7257d31ba61f88ecf201e72fbd962160f162ff71f185ced62b97d1707cf759481885c05e8c6ebcf35d95db94fbe4eef6f9026397f26ae583bb583f73d23bad2b1fd1e46ada4d170787146798a3b76f05b4bc3ecb3619c6dcd1ef95b16e5256b947e9a90b46df4c0d36b2c5308a1bcf1aa2314b1afa12003ecc98482fc2d91d8cf6346e9987e368e523ab98c4f22e0b6c4338d529c3d8f1511254ca76197c4aa6e092fa86ab9be4ec8640dcaf8f005e64ae80b559855aed2fd15a2b1e4b9b6fd32ae6b4c91fe9ddea0f3df8a02fde086c40e341f99d72643433a1a93bc274e2d95c7fe1f76c0e2b1a9ae759c661d0d29a2ec82a934f8795bbf99a2b85865692755765f23873d8e80dd728eea1d0a3138273527c
  | 2=>0xec080569
  | _=>0
def gbK9:Nat→Nat
  | 0=>0x977f03d226a3a741f95b4ad7ab44369269f7f8afa5c0972f8eafb0921c2fddf8e0c27cc5eed816d56f8f861b390ada1b13b3b807c5156230a91c4d04ae7c9f1862ed45558630ae62ad8a02e7e1098323c3849011c0b06d617f28318d88029b1ae8ccee46de9ab352e11b02b0d313bcd93d1611064d9a147fc3fac5cbf80d9eda32d0b1d11f5582bd8387b9a094fb5439007c6119b0c69c41bd3e47f523b5a43237bf09c4c3e4540171f66b311f3a10c740296f40c760cb171061daaf10e9e70dcea05c8a3c402ca2a00d126c913da6f330835e3ea578ab7dc4bc1420a66f535c58acb30b13ff6aedf1bab78c5329e9c836bdc5a63f885d379e22f566e9c14e61ae6f853a7d7f8d4485b6939ae40c229cc5ea2bb7b109b993a7ddc014b0740442b2ae589252504eae05b4db0702b35a827c59a297cbb7d774a5038be39188a3f8360e4acd5571156d245bfd055b7df863dc3236e247ab94499849b10a258813f9eadebd0aba04ba03c90d932b6f396a1fe5e09075f48773271ede0600e1bbc9c6d9104e5119232a9388904b5fcb5257c6d09f4ae2731c68ae15d3abc13843673e4a6c1ee5d2dbf3869623d9cdae3859e3a04d1d9af176c576ea67182452113d9d0803eab9264e77b82847a049ac1aaf1d9ca912c03db5139e1dfab518bbba3f29024b2a9f19f0918da9b982f679fe5a299fb136133853c58756d628a99c3e83dd8b89d1c189701891cd71d0fc1f36d1cf703569f1d2e2aaa5d4a18f8a1a04e8a9d8bf782f3e057c06b8fb4a7e437edee14b171e636ebe81dd80ba74d74881583ea7d3c8ba12beb340c540d3e60f74f8ec3807f56c2e3723fc7c2d022dfd01358eae71bb2014806ada1ce01cd29ae06e54612a049dce1d03ce63ab6815e90d5b81a41a75587371edb16d9a20022fdbdc39b9938780c1549ebd24af92f51effdb87c240e3f8f9481b1d5daf911397705a33fb2b617fd30a934547e213c09c336eba783f65d14309f936de9ba3b1768eba5ed35382d58ef5f805ec82972fc6e7526f38a3d23a9ffa66b20e8b821e94a02dd2ea55a19137b52b051c0c9ddde22648a06a88204be91bc3f1bffdc009a710b46389571e8ae7b48f944808d0fbb7a56db98fd5651ba3560362aa8eee69112580973a48311c4e8c9cac459f2f8cb7bde549f5581cdb88d1b8f69f8ab66bfc7e67b21da7f46963396d0cc293c31621ce0027fe99ce5392864386f92e06ad61414082ade1c12531a9c3ca071e1c563a9c5bc44b3c0c948a6fcde6a76b2a4d82d4c69f6d1fc9585ca73d68e71ff2bf1b2e89de95cb769bf117aa753fd55940ba6e4a9c489f83843ff012b650ae9c2a59ba636aaa26b7f40f012bef88e819e6b5681f9a74d21e6a84126ac1eee9430613a4d6113925e3f12c285c99a5c7f5044ae5913de688bf7341f3b9578e9cd415ae86dca0
  | 1=>0xf23ffe9134ee33d156e4672976082777c4bd833490222153c230a210f26eca48ce54aafa130b64c519585576d9689f2fd5027c89b8cfe6799ce788d1d4573c1c2d0f9b72cdf1dfc82398ebb7b0f4b7a2f4d3dc38fdf3038818c62884a0e43a555084f3838f35876f9e200d5d0af1f490fb788381ea0811a1022f4335de26e451cfa0da1758e0a6db0deacd6e770fa8e9eafa7e04a8749c516d7b98aefa1fd2d9bf71d37cbd3beb1f4428bed289e8ea3de59e255c8e28064d07466aabbf86db2cb92d9b415dccf2865cf11c6667b04a066ba0f928017626b088d2b0e4f635aff8bea0d1a44226eb7a4f9ae4c0e2c807753191f132959c496f0987ab501377ec22a2aa746e20615ba746a8100c1cb7202a3b123884fa9eefcb8d54a3524eb88c38c83db14342d96bca20baa00d105900e5e4a34c476dde0cb64345c32a184be6971683eb93c277d6a9a703c13dbbdc7f2617a387f1a558f22e9a674496fbdedd797dfe026f5e4b3fb8573db22b64f25c74dbd48a6e542c84a950411132c50e4983055cfad464d93ed55daa1f9724f4e17b96aab2883288d70f0ab042caea09a4aaa29891e931c71f59f52c3dd721169584537878e387510631790a1526216c1c452a1a82a868614762f5349a39b50273dc9dab1e7b28d118aad3bf57b2f34a7cb810e61105d661c6df5993f9af4ae2c94453871fcb5952e4819b9e1cd8684e23abf1cd79a893190c2f3a5efa5d2773f567c6c437680d77b864f13ae55915344e515146c077c487cc55c03163bcf0253b13be891768cd77873ed6156cde176a4356275386894c7ce3dc3d871dc09ecfdea1e21090acfc217765e8b9424f30f751311329ad668d031c39ff2c47ef8459a1bfca4a85645354818ea43c96cff591840062ee79b41b24ecbfe14a4cabb7be069a6ab14888eb53b368f7502d39ecec568ee9dd7e7dc81710bb4607b056331a631a80461205c3f747860909d2fc3cb89481cce7b07d3d70d66e7eedb81149d7112ee35cae53315fc3eb8b640ba76cd5b6465add8dbfbeca1968bb1381ed7393164412e8ee72d44e0f608fc8d70c20d44ff1bffed431fcc4e4223be7c0a44091585fcbe927237bded9db73d119d42f5a2cd079953c38dce913ed94fefe047b961205b31d0ff725ad061bde1107d385bf2df6c3c8833ab4e38b4ceb9b925dd8e6405faad8241041d78356ec8ebe1b2e2d50dfca865f95a84bd67eddc708f77744a8ddfb164a7a3926cf476bfaa2d2350385ab583cfb535b7d50d97e19391f79d27e23bde55fa37b44305e445966e66460a0a168d6a142259a0fe6cf8a7b2919a52b5f1f8aec712b90155e9d60ef12b14356310437b6168cd4d2fd4853271f42357469577e90947cba8029739ad1dbc529228116c3d71009d1fa86d6c470c7bd01a57c3532b1870895c95083f3457ec822d4a3
  | 2=>0x89f5c9333521807555cf290a97e0e43f810c63f59341208814e6f7a612ec110f061a37254430aac2388e5e6dd6d3466b625f9923a5acfd4c0746283be4758d0184b665d2794b55aca70367f23231db090534feb5ee1c711b599ed9e704bc28fd3ff104834a38c4e9b6fe95620c6df24180b84c1f5851a7cb939ed23457a9807e78a3096141e902a10adec142f326abfdd7091ccc63861533d802f2150f7e15f5a29e9181372e5534ce321b068ab9f5e1d9f5d2ba44870a48a73b63f0ecdaab098f75e967a2e2cdde0ac97211794862a39725795f2223d61e776d1a6e3a4a5a6f3b0997de9919251c8c5dcf543b15471719a80be975895d0dd2e7bd7e57392458bb00152f51ef568bf47797111c8c1d918e796e50988b1ec7583a8baf13b7d3c3157319780eb5f3ff2eafe14a6e9324160309e9a2edbc75bccaf1a5ecf573c9e2a6bd833e513cb4018f051be27c01f43fb8e0124b27204f4be09a9ab44ef5541afe55eaff1dc3aa3404a6d10c4b0aa4d01a709aafbf75c91f997f23f9eb3ec6dab36dbfa06306c0d95a2e430835d2cb08d736023d76fd3b5c8def03ee146dd045659077e2cbf15a378cf1242d78a77d161d48b7a69e50056127d942f1ed453820a7e9ebc9f03a5af6048cc5a06308a29a08436ea9f068ab8845ccfb8c0c5adb344748fe27e0f2041018525f56705577544e920910c6b5b7f1be6a29125e65c1f08184e2d4099eb1714b58d30eeb09ec1bef9b8d6a7c58f1ea60d00b7f1543d64fa45375adde58c0fda5d0e179716347d53654dd359237309ce80674317a29a95f0aeca244bb257d62a0a270954e4980ba236b6f6a35fb0e76c9f7bbdae6efd168e891fedfc1953d31f9e83566a1cc6d58b9da9bcdd2431b2f4883bb69d7affd1d985ae9134c8770fe11f3e3a9d992df999a1995da0dfb9808400bad1724c440c149419bf9b51c76ea01004874070964e9751f3e3eaa0476abcdfda8755deb36e509c39797bee31bb6bfc8c7ce233f49df591fe4cda76b764b35ce5bcc1cdc200fe11ce428f4195696ad9894a2f184bcc0775a6793431e8278819a22e84e526625fdf9bfe4e082111b495c50740d03fa393f7cfebda2a5780a866902aa99f24556aefdce1e56412559e4d03509c783611468ac31008d0da1f187bdf19d03715f08506126b62ab339138fa56444fa12f63c8001a199298b57b521b4271a410f0f0aef0e5dcb5cd0b6b22113abb479a506f99265a3dc3d7eec6e60571c006107ba45b266962cb2613cf95d9162e3a2f48fc1e75f9723a0bc219a270d63d170133d92d0bcd86f751ae6f3ea48feaa228af614b53118a9dc04d8a8dce15cedf1b756ba34f5bd273945e67c7cd9dfce5110ad64ad7a0864441e78ebfdda3dda389424c80223bb49013156833d656bd710813cc49bc9ed25600cac35db76fa4138bcf45c
  | 3=>0x3c9bb2867d39ccf2ac6c8dd10b3eb26c4ff222a181a319822b09ad9b1c5c76daa5238eca665ec600daa237f7c54dbabe2db73707e0b0cebad87cfef82e50596f912601dc2ec65006592d35a9ea8bd1c6ae0cb392ae54fe1e41a6bf8b832011e6c6a19fbf5a85740ed8e35e09e16ee34d73780c57cbebb47103aebb291d5c6899c206f49a88ce41762fe665ba4ed1948fe024903a015ee66e47eea404db10e2c15a7fc80a87d9c774ad1f20a2b1be07e7438a9bffbc451413161ff9e3655aafc770886def4f31ee0ccd00ca322cf5ddcf0e1a8cf67bf4b99f005364e640298f9e33e1a90f597b4a9f0d7d71d474915b56c62a6ce595a1fd53442d8faf093a896dd2dbc3b8f7a7c7c7a6372bef1b4e0bf30b948c199bfa7548a976ee8bad01765f2b8c6b6fb72d9434812ca6158e1dba49a9e7b613adb1a1b51da1c4de62c0af16bba833a96f722b94cb9d4b6d2631d9842ee62e552d072274db01e1719e7870c5bf441abd5470652dca45a795e92dbbd1e400f631d1db3cedc8f3e1f133fd16df3c7f2a79a21328cba7ceb516784fe7e059e796f358453b6f69a664f830d1cd5f6ac6dd3f618f4147bb490b629ce6685c702c78f4a35bd03799bf53f8345d97adae296c24f8a9dcb874eaf4bc6586749fc418ff28e4a2f010cd656d31c09649d50a65b9ca79df6e5ab7fbbb0d0158784c88a25673f9b3c89bfee3aa188bd3f839f903cc065e4ca0654771ad03a44b8605c19acd78fb80ef6bf2914b4f93f8a3322ea881f72444c1b255259853671707ded8166db47582715c4b0be7fcc20613b089dc895803284ee29bab079641e6025a8345295a6e2500ce6ab9c79303b431f3589b0749fe91f60a062d67705c0bc5a2f5839b86c87c31e61918861a6f3e94a034fe363ce935eb8dce74e481a177e5875f7d2f0b376af42b443785b2ce87e6fe02cc6b6588ce7830583f2e50c40914d6d0dccf36f3756ffa2b3031d763d7af5d2fd1752024d91e411679468e79be6e24256fde5e5d13dd0473cb1ea11b30e8683b6e1e7af1009cb87c17cacf79d5887ced97dec1cf2b8832598734f7b4967a09c5976097d20310a1b7a34ce70bf0443d6978d2f3985c66f08ec4ca44a41e72f2a31467dfd368708d13b4f4d19a7dde1413ab2c63fe364ecca7c3d7f5ae8eb16f04b9ff89a23c836ce62f361e22ea76ffcb3d01de54769172bd116dfb7e823ea24381eaa5de66a012a8baa62d4ec2684c59dcebba66a9d08da2f4dfc32c3583d36b736e58f0a3129617241463820741cd2e45b34fa29abf20d89cb0d4cb08fb7f65a1226bdcf8525b8cdd12a7174fdc0f6fb28fbd65856742955ebf86d0c03144903fae50591d65ae610c9432584add5e0410584f04a5461e9338c36c9a3766f0e6a8f47dd3ea6af023672cd8fa6752b913c953aeccbcf90befc11d8cbd5e984f
  | 4=>0x19b22cfdad2ea5ca79b5f2334b3495fa8125720a3e805c0a220717aee833436ff80e4e4f7d623360b654475b1b8b0365e00e6df323b7b6f7817109e33d064e101c68920f976f12e03c0275fcb24db992c718916dbf499faf2d59256ee8397bc3750d5ab0b694f01616e356ed321ca47e021ef85eee0821250f289eec935fcadfb6d6693df0c47aeb10f42de651ef1a3982078dcd42073b334c3da10c12f6aa41b12f60fb57cf96914a2c5266aa921236ec23bab5ed3305592e57ca357493437be24a4f9f6bef8180873d9f052003397b447eb78e65fe339c7e7870c0ad9142b349b50154079ffba7e9ae7a750356732934464953c6bef0a8df244c2898ff2f958321afb3f3a50186b17c4a8182cb18778b509cd23daea004a45ca6dedce60801e32ee3af5e7638dbb7cb8cf30af3ce069a2835831352f99353df9b4d26c28a663c2e455313a25c24b59a10125418b870396ec6054974b829648cb6e735edbca0aa1d6dd509f8625c138b3e06355c8197918e7b09641cdc454b3e8fd13b4fbc10fa11ca10f352e225becaaa84839a9aa5126a7cc9dacacc090b044c5ec9ffd4d5640244241a5cab916d689a3a39dacbd1e59824a51ff5bc790888157609f334ebb7283826347f7dabe4c36a9924ea783dfd10d0a836a7d1550bfa454154cc574a2e7eeddb46a8de2aa84f2439c56ffad9a37a95eef361717775c9c973b9e1beb9c01958258df114b013e07ea9a20c6287700ce4e10e70fc71959afa79b11522873a274332311d30d0420556c0a57b03c6839a0cdc37d13f46303331477b5f5bde110054d67783c97639b144d8f08c0c53a0368e5cfeec923ee0dbb4b1b434d6da6ecbcef6fe12e448ecc5e066a827134b3f7e58ec638db5259420c824718cf250e1f29e5b292bbd4d646d81889bd3dfe0c822465bd610979cd81499752698dc7e08d8696059f3a7ca67f12fcb02d4861ec4fefd757cd7808d88e85ee7438919afcc6a97e2cf6e662044a9ec0c9b57e4bc20c200ec0fbf1f97644ff1058841c412d436a305321462a804fabd15d218814f7114a84055f68c6669ee5b7b48b20030c29466fa28225febe1b7a3362320df02ed0d87e769c6ae2fccb9cd8046308e1f21df2f66f6514b9d268685beb85b0e545f7d50e122b203a18811b482716135baa5aba0d54eb0a4e2e7fdc1a372db8a1893ffb83038dcb77fba51e6315483fd58cac415870edc8b3440beaab1148d62790057e9cf171a9988e1c490a857716b808bc231bc916cc21d14ae7232d237fa9cbf22310c9fc2983f4be1ee391c258275b81ffc1ee1bbf98bc638ae31be3b3da957b4b0230ec6018946d34751da3b266281b819293cc14d655e951409ca67bb16064467eb0b0e8e9b469c27a4cec0c7dee6125c4ab6ee2cd5e772425ce73391a17e74ab0a5f110995faca6ca9e0a9e57a
  | 5=>0x1c9fa2bc4372d6330e13f1b48ce2fbe000fe6fb2f8f397504ae7a5ca32a1af97934fd4073866ef1b40d1e97eb6f7ae8e2e3d863aa09c90b130ede05fddbda17bf9b2527252814fcf90c7eabe7c397685c6fcec77fe31c35fbbb3c0a6f538e4058e45966593311ad55a3bf86f08a9a94f5fb5fed8e5b4a07f4400e3f2f598496a88e0b52eae3b5b67c2b2d39d802630f0c62dd6e426ca28de65beab616fdb90ead8ca859362ac631fa4977400d0aa7f13eebb8902b4acc88c520de7a0e96b8d799e8f16fc1114f059205aafab6d698a7a57eacddd60f3f86e367f1eb4d2b38820f247cbafab2a106b71650f690c32d4d93de4556c22761494e0a2a1d3d5b180684152ef5a610b5c8ec30571f8958a68793eb7b2997f1b76ff736cabb0e5f03dea59614d94820826380108e67714aa2cf870d8d004774a2f8b162f4ab4623d3f36e0d2d8ce9021ac97aacc1fa5f0a6fa15bbab48dc03b986dc2f1e7218575e70f748bfa4b4e343f46f39f2a6ed8246afe4fc486d2bcb17f20ac6bb985446de1a098a09108338d7b8d300ef118889503cef4598d6c79dfd451d24206b849dba63fde9902683a6a6c3d4ca17d5492fb9e20b3fe95341018dde9f6ab1f2c68f0a0500e1e2eef9f1939300ec335403461186bf036827496c762fa560ac17b857e981db9a61bf6f7f641505c50dcba8a1c3a902b37e1abef85edbe9a525716ade712318fcd5f4c421782b099ada4dce7f59982b0d2fa7787a740da0ce675397419205253f58df5ec2f9326b35488c8167a2b1f6fc4695277141aa0eb0ba5cb4c6b8e8049cad44930b50e584e6611ca8db5717260208ed4a287a79d1615ded817d6d6d630846e9c98f3d831701532934d715e24873c877b565be6d8917e68e5ef343d700cc2b4c3662ac8f0cecf232d831acf0e942cb4035726f1cac9125f42cd51a9550b65242c25755b44a543ead659c62702bdcb2cae5b4f11793a7ca2c4645be8ce3f48199c2a89906b4ace9dc56a9b9afaeb97c0e4788cbb664da304e20ea852ade8f7c885ae467e683d0ea3b9b689bf2e167f700d3ee2abb3831b8174454714500e7bb12d42e85ac203d5b944a120d38ae4984581e415bf1af93234e87c4c158aeeaa264648f042479e8b6e2ef4624eb4a5baaee29c7fbaa0d49fa71bcad813a260b16d44a580c114eb8352ce58855e702fc4b7767c93e81146c718a20904940a642f0d9bd80c1968afb6d63fa5f304e41078e326b7379492e77f25beda11f016d5bada08fc87f05d696bbd0cacfa53bd3ff8680b6bd808eb4489bf7bc4927117c2f47f4eb52253cb98337469a00c0db1a8cfe08b9212bafc252027b882f4265fb05b630fe843bee86d4ce515db0d97a7fab8ee4bcefd3d47ffd26b49e75fdab2b52d5fd3423f5701439f4b70134ba1f06acd6a75dbae8b86ad206a5bfbc4282ad
  | 6=>0x92e3a0a1e4b6cd6c097115a38c0f6a4ba72f3b02c00c279757a304d60f9b039771b3eb4a494ce488c725b107144975692d7891aea2f85ba8d0bad900290a754808ba7bb4e4c89ded97bed5f7669ef00419551bbbf1aea0d9d6fb07a1566a44ee7a10390771cb7a5cb009c9ae99a462f1f820054785b366b93868f977cfb5433bdfb2b648c465e0f702b3c77bcca969a77ba88f44a91f26a92b4c72b235ac59174240d815243a90f8421b9c682c330c1f70405969ccc0333f9174bc24dea4206017effa22af4b0a5fe23d7a81cd65b038062764010fe8493a467b187a476ee14d088482b21750b476e9d5af2dd6ef423200cbc5fe28345ddaec708a967da0fae22b5d70dd384eefdff9e72b52dc9c30ddc16883fb3bbcf9d4f44658b1441363e12586a689b5fa78c1e5cdab2da722e92a5d83b022387f2f3615219ecbf18c588ce51ab5d3307742659c668694aad0fae4c755d8b3dae8a053a13deda35040065af025611567fb5e689790dcf7735aad62936d7aa0b32d505003dad4bdc1f77742fc5362d755e61936dddc72b3414de500cf5f252e8b0588e69bbcc65616f8ff2ae9bbaabd826ce20115e8b9d460de9d847a146bce9c96a2c842f8a92202e4dbbea0659d328cc6c53a1441e0fe4244f19067c67d448de21af6d6393369c82ed64d300c5a9d6d05bfc7252849f5b1514e1e42d577f3c976461aaf84da5f1274eef5f3140dcbf3d7ccc5749f7169d83edc09fe1f08f0479ae714e05a9bc81bf5bded1de8db352c9f678bc615fc09da1b9f90a4e4939835edb81f3579b141de9f990445d889d36bd99faaf301854d18031e8cd81b1d0359fc876cde3be2e1e7d92273817fc0029e4e63b1835db697e9189a34f516c95967d6ff354b334dcd4469ef577ea82665d1c5fccc0497c971c51513a25e90f63dfb50545a301d60ee8f8b45f73d256e1b7596b585d9a33f0ad3859ffdba41c8d8c40ec130a151cfe03f3e11bb6da476ba252bca5601f76e2531a35e4ce2a23bbee77d47ecfa75be0cf0b438cac8a9eb6d27276625f1144ab7e7467cbd36a42053726f4433e65c12cea2eeba0f2fea5ebf7e35bb2f8bb2a80a8a440bd478386f1833be0fea0ca2ed987cd7ad3a6ba5a78cbc86b4b6e3ba37a46245fa6dd57a2d339699243b4774c79c6165e20ddf53e00b9663fc08ff2bc3bf1a3275ce6c04fdbeecb39bf0efdfefd9f490c417b64b5fa20aa79ca1cca9f83c8d3f36ef1f30fab82b308a106f38e1a131c1e3c66a3f60c192eb230d54e2770d4c783815b8a15f34696f593a297d617789912ba9db6f4c771a5a27973f6940bd3eadcabc2f014fc4845c0675ff55fa3f06585e861b67818a1f5adf5e6b02c3bcee42df753b6f644b5393b8087be7dd9c74dcb2808cfb75371a0679597c3b224a5734c58c38d2f6d934ff324e346ff3877826da08
  | 7=>0x2cb4fc9467e34353245143ef78ce414594173925e35c82780188cf20b83aa3b32a3e3a49b94b06a2adefcb44995273d3d429c79023a6e46613a6245e0b157e4d5b9a4d6cf9f14f7da7059caf10764be3f6f3a325e5790fc1a1588a6141f65835df84b8f487a00ddf6f3ddf8f00627e1eb09b4b2e9f5aaf3e3fe283868bec1e0b7748357295bc0e2b0f25964f35549a2dca67f65b92dc682e772a2fb0a7745a9dae9ceae062bf43d51d108db2b0d5f4503fa2fd1aa5c747a07aed74766cfc10d932519e8b398ebb789678a4d1bda40f7c973af3b7df940c8fe740e5b49e4fb5566e5f0c85b6ee02dcef89588761210c0790784f1366b8bb00c25af44ce3a0d1d63f93d21ef4fc7b343957da8f3bb7c129e6efc3924446c2977c6afbbfb5a34da3df839da70fc856f90b0f119298ad95e4f33d4060d518ceb8119949bcf3e9e744568dce479afd6a3bcb759bdcbeeeeef02c43b300b35242716a60eeadc6987af219db1b1572a3fd75707399340d62df654f4a5131ba170dbaf205dcb0139e596c7a317690a9ec8b435f0ff7266042c3237200032d9342faa46121ee08ae9e6b0ec99e8da31a1f2f3c257117e2c46a05a782f5c086c30f5ece1c91c8b2afb928eb4a892bd8ab7e49bee8cc2bdc8a01c69fe5027cc2efdab1877a5c55017ff8975ca8a0766e29cca9daf4c88aef734c0192e0d6994e3c804ce6d1c7b97098e9dd5a642c2cf2ef748ec027cec5bdfb41555aafc073ba2c56f7f57eb6dbdce04905cf6b3ddd760d23adc24c920b460c881f44c528959fb8a81c7f1b4063d1f18896a8ccd43a923f74794d81ce5ef43869543c046a25d5ce5ec13ded0c5ab883317b024066856efed9805d845c0cc2cc5ea7425f6e4067aef0f7c4e31a48b41740953108777d14cc532fa0a2bbf1c3112a02fc9ebf46c91f39d84d5ae7122ed81ca36c18831b621f0b36d62296ce0fa96b79926482a87a577b755117c4a4e3e3efd8a7e4158c61b9e528b8414e752f8e804b7b6be07c7ad9641216aa2d17775b5fe90813446753a1d1d8b6cce6daaf0d96cc7efc7006bf8bc1dd87807964e393fbcff926c063a17af7fc48d65f7958f1d23497e62eb6fc95644da168087412c71fce15fca720fd8f636c94ecf99e591b21291f8b79e1aea52c3b96a55a4c83d84c71911a18f37365edf8d4d1a48c8d6a20217a1e2572a1bfb85848e7155ca80ae380b60640e3df70677fbaea461eebd10395b7695dbb4ae00a14325e95298b696440bfe9fb10271f1ea8eb092cb9a8a4e968237a3585a24aaea67c9ccb7c0c75705458ab20d6837c336b32581abd8f15c36925bbd9251183d17faf06e6747b513a159d2fcbddff4961bd1c796ae29941d8fc0d576d018ebae2666cb878b0638860868dcae7fa694b37d33a15afb637efbaa473eb02752fa33b23b61950d5ad376afbc9
  | 8=>0x39ea8ee528a435f8a1cd3f391c7500f2d5f58a6f548373ff63d11c5a6dd7a2021e8b879d5fcff815058919b1ed3b5906a6b4ce0ce0936882999c14a8f64d0d0735a9b012c686ac0c06544cd9f65be8eb960c6071b8b4e5f42326127071965e23b3c1b316725eaedf2b22f80378d074f0af454c4531ce23814135965a86c3c20923c0d9825bb1476a1ae15f6dee6b1d2ed1d76957c22568f691772d7dae6d7cf25f27ddb8dd9fcdc630d0b9f4c10a856e4ccfdeb7be706757700b44b7853cad7de0f4bef6c21eaea1cdd6b8d99cecdafbd647a87500052f6d4ec84d9fca6f2407d61b6208773d49371d4a4db2079a5e436667b774ab547b5e02f8086ffe804048447f9e69688dc49a321ab56ab659082a9efe9f759acfa4cca46d41cd329c8ebd80e2f3f9be0d7d155b46881f89fe5e792f02962223b02da8041b67793c508be426dd95a7057f9eec2c0cc8ad38b8e8f4621e10a4f920e28ab7f7fc3dd1f5cb8f84e3f3adf5a9003628692d90bcdf0285e6121470988846fa9ba6cd2e490dcc7fee42b23f1bb334bc2943ddeb1ce5e4051babcb8431db11d061459808becec9c1e0a135a5b05c2f8c1008f282de3374011cf185f4dd1cbf60423f9e44ba84498c63f71b7211c1b90293de578d903ef709d60c9b5ec838301972e21b76cebce18ca31c1b29c7428a16cf4ebb6f1152ed85a75b43f1a036c50b74e30b0667ffeb91f1b907b63bafc9a826f543684cd4ab4fb65ddbc172387e15e4c4ebe601ee59a1db78e9637699a4e3111a02b62a52a87dc2d607f9d7b90373b14cd9a3fc9ebd79433c659215afe8fc6baa4891e32f98ffe2e396e65120df4156f55ce0c0a418d3f2fab44f8caf0ad25e6dd9955b3c711f60781f65c35e9acf2e7305ce19c15e6daf0a74590e7b1cc35fc07368c838c805b6686fc4d7821a1507165922487a038f6e6775a7adfcb8e0be41fdbd05a1dbda03dbd4a1e40a1965fc421dc37611805d79186c54da7e68cde128626abf45d744a310ca8444a332a2d0108f67c501e3965505aa485bf232b7fdc10e29ec09865dc91e2a47feae3a3fa26018a44b64287994cc32bd23a6e2e50f30d906a0c2dacb666ace3256505aa697259cc998c24551e614901b9a09a82db0c8e58e582586bce5ec87b6f61fa0b26d1769e8939411c130c73631d82f0415b19e51fe2a94d343ca2cf3f341c7e26f80b41028ce7a718fdee23722489ef57177eaa99ddd6730ca0a4710aef9aa8bc32184d22d5f4efc5f359855d1573089e4d4ab0dac835146450e6296807775e5d1b6d85b59067ecf8da9274d8999d89a24fa3d2fdd58092d59b749c34b54b6b430b32bb6801b019dd1f0c3539804f80535ca50ed892e2668751d2f55fbefd26f5049cf374db537a5d25f245058fa7165554c5eb0667fac6b7fa67c62e39f4ed219834d741904a1fd40
  | 9=>0x77341527c35eb9f622e2771ab62d1c92cdaa7e4893e96d65938f6639c993ad63e34080dcb5273010eadee34549f4961b382d9b516f8890f37c3304dff63ed7ce7f5c809f11baa93c8f9fd983adf35ab182d45b9f1925d2481bca528e60faa2fcdcd9623d6f7ca287ead29d94bed74ce65e068376f970b7b0785729d2e1d5d63bb27e11d961ed53506d67c61a485508ff245feb99135392995068946a74a968aeac2941dd3880d10d7c9e0935626fa2de52d0176c08e064dd7f6e4bc1a17e3afc835d6264d362f4adba44c834e3741834a79a594020638eadfb36612c7bad8d18e9da36a60b4983d096844d2bc74599e46841f9397a4330c7337275fe91e594e03d574f6e0e5d82cb772a6e8cff69eacac8b49541eae26626233f494d4659173661babd7e69062218b1501d2d051e008ffa0303d08aaebce13cca3a12eee5eddb0033959755446e29020270a84bc3f7e2cd7bd2961d665296020c0de13708016045bdb6e3fba3a963e999d4a938c1704c2f09a22cb1663a262f302f30639a6f39d8fbb332282fe15be4afdb52a3682415107c9a460e91e2baecfa81bb7c5c99abc3a34de2dbe76962413d31d5992d58391e3c45b32abd69bd273b9498a20c052164d0e35af2ef218ebaaf82b3a1e7bf58dc998e6f02637a4d664f21376f527e0ddb6898cad7f406aa900c7674876ac3488131b42b453b1e30b1779b4bfbb2d45df25f4e05ef1102825c8d758f5c06e55b4d8ecbaa4a6ed13cfdba0ccac3151d920b833c688ce0512d75affa367a805c3481e18e7254715699c642deeecd0658cccc88f58495506b3d3b73c0e514cad5745b130b0c0553853c61d5f27463a5c80f6bc115b7f9f9d1135e72ddf31b4770703fffbbf24297aa524cd876ac481a0dcf61e789c10d467d4c9cdee832f74a440547954b8f1f735cc16477d7ca680d0ea1313a0e6b1bebced2bfac7e131b37f75d78099dbc1ffda26d439d6e4c2c9046a5041b63a1b7b445e8d6bc8e0f0b21dce31281ee0480b8a9f670c125d3da4a150a1a172dbbbc070730d12961549f552a6c342a61b9b031f5091d9486f498623bf87d16ae5a4bfbaa554039867599d1319a7ad369888244a5c5e9fc0ab158bf575d26b2837cbda00335f1dee4410a5b471c05e3b4d385020a102733278b6b2385ab3cf6873360d728124237df71828180acb0e11962956fa02bb4f723fa672248e37bbf1a77dc7745a94ce620e6d2e08dbd3687bf49f679b01a6d7b8ad85768825e5840dfb74048bbf4336606c714e1fd20244164dca23e36c010e386c1a2f286963a0cb96856c24cc047274a46463b8a57acb1301102d5a8c88654090392fb8e5825d74b8a9bacea1623acf3b90991cc14ad325e39aafcd0798a9d7f2fc52e14c37e58889c9f23728d7878e0f0d149fe7f54f9d1db62f436e53eb099ecdff43c46
  | 10=>0x8d1b3ff93d3c2663762c19b5b071e8fe5edb61a9139250b5ee03a243b5f09eb52e34e5a9d065bc7b1fb718c197d7a030bd6e38b64842e6dcf9b63195981df91530183cab2c70d5d07330f016f3ede514f56648f801d187a79124ed9544a10874ed8d6a875099e0319f805a38fc903be3c89d33e2c08eb8ecaa9f1fb7888b568d18e5d32c58eb9e205895b245b27f5a1e4af104f988b72418f659d4539e604a4b4ba0a86d5a5573df061bc2328a6c6133cf86d0e7eeeb01afea4ca4624dfb5b04db8c5f59e61cf82449ebfe7bcb4930354f3f399da8db228cd6530b18c92d5a6e108371bac03ad219e7b833fecbe2b1720f33d5ac9bcd310f7cdb3d578ed62dc145b36efe2abb3b7678709a917557f2338cc667cea6f955de4fe04458f1510822ff09d17666cc538fc352e46f5950aff380570f2604b3de4e9e82d24bca762bd831e1c0b6b5e0591e8a1c3e77e198494787c4a930fdddd49fd95d2856fe323bb375f940cb00a06ea1b469d31bcc642c53224f780c1b15a743fb1d211e4f6069e30441c882d12e3bfaba2c8ac270c4a2d8169b1550d70a09620fedd3e8d3cec99f0e5c2d7efb7f5483d04b195539e9e83cf2091eafaedcdf4bb0707aba861fcd0c2b6d138732a105a26a8a7e344fb65d698e1f837479f50da0d2bc3c356c79266aa944e2fd644dcc18a5f9071a12ac12ecd388c4394f8a694269c06e04b17ad13e9a2a04f906c0265e1ce604c0af09e534b86456feae636c1af02e9d9a6165c9275646209a74413a3332bdd2791ad55cfc9b6de3d153aa541303338fe52dd104d16e37c87aef8a106b6b091bdd1cbe5de33d56edfa9dee2cb1e0535ad56d23da6254c4676d28f15a094944b7e5c6fda61bee19fd22f0105674404b89c6082de2ead00ad52499d5a49369cbe8ed98fcc257cdcc90ccdfd12ae3b6492298555466f79a87fb9d0325b931a1474b84bd3244d0d83a185d03bbf6ce476a5167ea095c50187b77aa4efab0da847ea015597546200c53b4e6f329abc84c2b89af07aee11b886701fee322e15b3aac351096a42e73ffc9676d6e289cdc8ced3646a96adbdaa6f7bb42c5472d20428855590f15566e381f317610fd4ffee74603f1ff136f92349b6ee600729ba2e6bf9c7a865f23a413834c3f299a631a2027022b0506a729063fc29c9352547d954134d905c6298d390df6b683055394767c42e426bcdcc2f4d844031909c581ff39c77b0c4235ef823c70f9325ff1a83c31e37a9a4585984743aad0d0c26243e4cddc58c53a85bae4bc39341408b7a90be8679460ab826d94f5d0d29c928a48c09d2b2640706034a1d99010e88fb6e8d82618e7a0e99e85fba75bec74ef43aebf089e2ea8b05c48f0b7c87b4eea60a69e52d80c3f3a40c5ea23e6318308067b5597bf3b4b8890f53c75580c05569437458b0aa862d5ebb6
  | 11=>0xb06533e3c9c0c273cab823ff5b0ce3860ff203d5cdbf2bed30360fce66f531badc05b693c59036f031ccea8fc38f3f4da4160ba6ddfd18669d975bb7abed444d2faf0c3d76378f882dcc9be24f6d0b4e17609daccdedeec54c8b284520559c42fcf9ff315570c0c1c4cbe4b9c8c62be1146dd60e3e5f961965f4579e980d7ab04e08247307eee504dbfd37a028ecd905ca9af13ce6aa43c3f32680d115ea37ff1c43d37fe7c445947db68ee19b7fe747da96982c4c98abe64d77ce9fdc357153fd0ab426d19760198d2edbe94e57140225bd1032b3f92290061dd53a854b483eecc83a0f5e57fb3e17fb1c69f2265dc622ba69020b2e36083cf3a812aa74783d4e289df145a93f5c996b503ed0a9df77696b99150ded441bcf2c2af9591d0b2498f79842f4de289a57021c25f17e310182591a092222a8fea06fe53b71aa9e78da6612d3ae2b2c32ddffb2af4265f6ec3273077084420cbace2928562fb7c7b9091067d0a5592975b0e253b3629aebb0df4b748366407a0aad01c91a1597670d9c2cab93ecc2da50729ac9426eb691dd688e5abe10bdba7cacbc25aa59b423ea89e02ad5ddfb40811e52fd8c0ee4f082a4610ae7eaab5fb7b3eba57a520caf037bb786adbce7a138a7472638c83a2b6afb3f1d50dcd557f2e269af270a9b109cbe0736fd5132fd756187d7968a95d79c827f92e3abf31d01ad2b9adce5e03ff1a57d69f5fc73f1b69e187979fb3193c9357e2d156e17211163574715c2acb1dd92fa75fb5584db0005ee1e206077995c5072e98c3c78e6a355f43742e6bba93c76a7810976962d664333845f8f48ff01ac309e2697bbe7c62ca48b7b1169a8b2ecffd6430bfef6060f2072237cfdc7b1a9f1aadb35cf25b329e40bbd82a2571d9118fc027c1df8c73ccf2469605202dc79a4a41051512d6a551b272c7be803c9d3c3735e7dfa6d64a332ac85222fad250727b5bf1a74f5770745f41e9753880aa4338d07a2e22a2d5db49fcde31cc7ba20435d29ecdf86c3f10267d2bcebf2766130c930f8b4cce5d3f358bfdaf2741abe048f4d8fef5ded5ab7e398a991a811afbfd4537ff9803ed39aca1ee417c86a179dc7df9c55836f777a14e3d0749d0235287f275785d6f12e8b306b14cb7399916d6fe8bd0be62770fdec67810d595855868f885d23d798ea5974c9362e34d760cb53d0dbaa7c3ead20b932aa60555d06f1e7c006a466a88fd98486b70bdc2b100c1f0786bdb20c808cd9c4336bdcbc8c14122e563d6d84e19c05b3429ff25f28c40068b088fdb82a7549b42d4205940f17d9474c1fcab633b4bb6033954cf33820f8f9e99f8bc53a562713b2be125d8a00d82eacfeb5d752517f2530b4388a30b9706b7f3d9cd9d371a8d29b5ffe196883d38a6362a871e51c4f6ae56b736b5d94d20eaa018e68aadad6b1f81a41e
  | 12=>0x54cb2a214f718ae866237bdf7ad6b4a58fcfa78760202f7be1242373ee381d911c00ab748a036ca14df76e2ec1532d69f0f72457b911cd455e5559041b92cd802d8c92c034f3ed24f2c535b19a34892358cd92480792ce97fa891b86069034b70d940cc26791f1b4f307aba09167cf59fcd26a10620e8aece834660fcb9cf9637879f8f275962514f60e74eae88ec049fb6438223d143ad24b9f3eee82eda87987b87564c46321dcb2bd7566408816ff8e3e26c291deac18bafee1b42d54b81f2906e52ecb50d7b1d5c9e480b27c597c3cc07f100d256a391201ae1247b849fd2fd922576ca3182c916767a4454cb20c65cdfcd4f88292fbb51373d432023920a281ac0f417c56ce1b3bedaa7b266fa8258dfb95266b102213d5ee54f683c315a5db32a7c43e138a9c33a14a5975218a0d54297f02fe44bf1cf4318c2a1406e89dcb30acbf27d747d92224586704528128b6bbe93097293d2af7290097402533e4ae38e55de259763700325dc1ed51ffde0c6875e1076dd9b75dd22c6d7a7d1773f4e276fd3065b6dd2d04945696859b4d9778ed652155947aa6f44a2f69368d3046bdcdc6b721a5f3574d8351f42e0c64f526f0b9c7caeaa86142e91553d7279abbee3480fd6227332d1ee01285bec5edb087c6d11af1f210445d0f489f6f58abac03f0eef3a4d857cd2412f8208d52da52872911c3b30443a92ec81ee388b90949a8863aec1163406e6ea0baf8357fded9d9b4125cb6f4004183459b265ffd8a1398a4962f9d107cc1a3400b73095cc6901df607598e0be56f594fb4d73562ba6e6bb5a57879d65fa46a0b5cdd6e98698bde33c868460946a031480a0cf9e875bc4214a3b9a882ffe287462b9b736cc870c98874cd7c53e9dab73add9ca656326dda01e2d31ce1906d1e873bca1862a3dc53323c2ced8f12adeb73c9a9451beb5724e20ab4554c9af3d5f1b068472113fe50354c5f3cd54461249072cb526e77bb171f2194d7cdd0d9e921696c2cf9b92065791d4cb455a2faba8356a2d52e7a0b0ae2eb338b70f47c5832d690cbe4a560b098d4a18d3a0e8c6197e93caa9fcc4874f44702c5d31b962fd7fe28176348dca2e92ac5477a29ed88c4668b08f974502377c29d860c44a21bc2322e52dfadbc454f9ea6e9f5c70af01bb232340c1581a3c4b0b999ce27218547d67b59184e400469c02579bedaa031512362a85e49807d334c813ae3b9ed62f098f1a13d78d4020b0e6f6daf385e007225b8f1049f6ca942f1df17e8fafb012cc13dda0300d5b8d9d3a29be431df4f56e9386fd710598d49e913a9d4debc4867949e23ea3d7fc7b56c5f7530ef66f9a50d4d47ef0c6cad7ef272886e4c1fba7e667f4c130ad0563dcc5eefa669fdd859d00e3f0efbbf9f3b40e173ed13b2e9f73d8cf5a8f5fec0bc97c643cdb775f14e3c6db52a
  | 13=>0x2d6703abaade83c1daa5981df69737f1092b11df11d6fba451d5ab83b4c65f09d44b1d603906ec81ecaf78c99550dd2a32867455968eef4c0df17daa3aa7cd7194efd36b0f883d1bd28e3468d75c6ace04a4a58a9493621ca4062053862606184d5f420e97fcf69fd9c27792732694f82235d5f18b9e0414d8d0df985c98518fd2b9a2d41b7a8b4a3be4c0063510fe49729efe28ebbe6b6ece73da21bb7791255ef0798db0e1bfdeb042c4548ec26d932034c32b079417834a1ba548f246b7352ac29958bf8361da782a5a078fa27be66562898f78249bfb690e9a12400758c7567487c49a3f46938d9e45fbad1c631821903d81fa18d473e0648aa8e952409374070ede286a9e6fa9c41b1c532cf5900287340e43f44d88a3fdf2cf8718500c046e45f68b812779a222835cb25be66574ee2d4b752d84a6bb4a8d1597eff1a71f9290a2fd1ca1623cb245235c149bbb4e629a6bd67fd8683c11326d0a62890f16ed84baf7c04cf9b6bb3cfa7e1574fffbc6c20f68b48cc23aa9c5e13db56de3955314dea2eaee0f6286933712ea271714c7ef5c3dbd43a059b19e7db10693ea91589559a20da8e2165419d24de378f42f53757950d7e7ff33b4786beb313ba9d4034670b19515352d9dff4315ce498c0e60623a616188e8fb7963af7cb8c8daed0fe7c634170d7f402f9d3c9e6d9573b8faf4d554559b7383969599832eef5f51a9bed1b70c0ce168c370e990b5a0103f639516b966577d14e9f174bc414bbaccd7f53456d105543cf743972998b341e32cfc53662df3f8d0773b6c1dfdbb72fbc82a81018506f541c8c659ca74e06881105db07c6805b9e8a713ed594c3c30c537a0dc6fddc16eefa831269b0795482e2fafc7d761673e931d87bc92293af6ac72fef76d99d619b94d508cd45f7819970c1f012f74761d006e1ffb0e922ad8860bad3bd4a2091916024716dae94b0bcf43c080caa11807d59f0f6bc2bf9a5b438062535d695c31fcff4c7481c58c58d517e2c8d84f2af5462a8db201df623a9614f3cd4949f939c363d1c0efab4b68eabd4a44578a1da8cb9d414232af9f6b02e4d0569088f04f2df1655861d14bc53211d7fe2efb5f9f0f0149f5e1f74ff5200b8dc65821501d8f28222bd7bd0ddc6f794580008395823a6a296f3be19d4cd6945aec959944d07541effb7133526649d9a80d09e4a14c19f299794cae5094b6f85311a00e988e48a64b23739af3812f74214ee0cda192d485f0edef7bffc22f67d05b3534587c5f0f2c685e3fc56a49daa929c8e666ce7a347c5c503a26c56dfa8cf836d36bcfcde6e42f63b50ae96bd6486da26c495136d8c671d1f5c244acb5765f11647febeb3c43199af0ead4722b0ca462a069847a54145652362a1230d397d1b947b33768bb795ef057c728dffe94e5608eefdd87d30da8c9dc816
  | 14=>0xb5ebbe9a8c15c3177dedba896c1746755bed3fbbbc7c79a93f52976867028665141478fd71d9f3479be3b1358e40512ed2780bc9bbfbe9c549749e2ded013cbedb14847f119a45ef28bb488afd0330a6a29f5485a29a5623fba714b4095060f69f1ac9f919ffbeee8a4ea9ac2d6505ed707be690cf0f696284526942de2577dbd85b930b6b97a7ec4b3ce8e27713d67a5aefe5d449d7f6f72297dcae41ab57f67fca45afeca739bf2f577deceda3521b9849cc6b5b3b3022e88f7e49d473aaf325734a1375cfbaaa4e28c219130f7d167096c9e34e8c4f29ec3de720215a47c8764a70f41f4a7a9a4335b055848002ab18743d63458917d81ebeff72eb3e4811b32f0a314c197420c1e7203e8a50278011f6ae47ec785031b78aba22362c1001d65f75bd594fc2a3902fa119c388f5a6c48c01f203479e8cac0273dcdc7c8d40c4e79686e5cac330e9afac9cb03aa1af80b8d408548e6ba83e9894f4e2d5ba73550e37bd9a98870df3179982cd19da75d1dd6a2453fe75e3f1970ed6051f946407b74c0bc8e3f3d45aeaef7fe3c2f74e54dc1d7e8ab609409f05629ba458f69ccac6824154effab584a99ee557ae4172bd50a9d3325175be08c64093d0fe57376d1709595ecb53f1bff6f71945291462647225eef1d9ab19bc15e80a05bafca731f57a2cdf6975a382d7052096b53ccd6d1b77fc58e99256e78b717781aef13857626a95922847558e7a676a80ffcc454c53004dcd4f7a53d59cb804cbd7bce7fc10c6291eeb0ee1db9989e57ad8e757acafe5aba6c51376bd1802467800451b72eec0ba4c4b3e128bf2b55b741daf42ec10651a37998664e39d528f044232e7cc4d582dc8f9bd760dbf66d59767d5556860945c6236e187cf493e73323d89aa46362833dcd678bef861a84bd772450f9d1a8f8530576eeafefe5cebb5e86b6eb38b2b6509ef896d0855f78ccb4ff88ca22963c49adcd4474e8cd3f8459e1f5393a8d4be9fa1b62913062618b6567674b95e03cf425c9488e3758785dae7fa3ec399e62bd2149c70ef2ed266c0343546d5f52d0e83c7d3493baef199beeb6c72b1551dbc7e8c2cef3168f9518cd86f1f045aa124a1f09e67a32edf5919833e53b20639a461330091bb343f4c8ca356127b21a33204f9385d10c101844e3d7c870cf59b571ddcbac304cef5a5ae0d2cdb241830f5edaef38a2b484b12946c1586a6674354a79f5f25dccaea7bdd5d2e9943f7e07e0e2aaf06a616083249206ea0ef43de2f788c2eec84e6960f993e4800fa0f12ac114b9c9016e373c0a34e6af70b6b3d7e2030b13b2e48450ff4700aff7dd8d735d5c233cb4c2d1c40ad1f8cade57e5b88c5884131a59ca82645f9870ff3392009fa96ab8d897191b9b159e0914177762f10833fd16cd0103ac68dc7978ee90591e161eb0de91dc18377c0b4c
  | 15=>0xe18d4ef8718854f8066d5c5ceda93b8fc9ede409fa1d34ea0b3810beb517661e9264354a0e145ed1e3511accb256969aad50cd5b5a7050912c635fce8e50d2d7257df3131f9e3462248d49e22168a489827182990788d1ccd5a02cef3548ef05e2aac32d75371236c99b0b258c7aac10e28ec43845c001c4fc965d9c86f17d0d9b60161d3cd0944662c5cd6cc1d35eab5626671ed137a493e6aff33d32d39327ec6f51d1b5cf782855a6de44052cb1c0db0a04c145500dc71d20e0d8cae686237aafdda923faee83db3f5b1424dfc0aab584aa5a8a31d84765e7acce91b86082706f81162ea48af5ee357563c11e609055019b64a074ffb3e70d6b6e2674094b3d70ff5ce8dffef4241b4835de6733b55b24de1efce7494aeac8a79e814811afc4a34f03f6a6160e5514068ef1fcab6b8938bcd15286791606bbb17ede21736bea7611d51cd4c6065d07ae847fd8698a193629ac15394bbd74ab95c5c50b4714d6edf1c8965b9302c531b48b8c2cc1a7bbcfe2e838153e8b039f6e4b54936e53ae918f7df2ca82fd241b87e5d570e644ac186499be9a32da979c40bcf26811a99ad079a92f9816ce4e65b1d00fd52a8492ea8b3a04d2c00600a8d8d6ab330b2703393b4e6729dc2af986a012ebaf7a5aa5706d21af045d7d0e375c5319977fd52c98be6bd86d7bdffd1967764d601c6fb72d2d01905fca12d85890e902dc8416d564a280b599700d1bf1abde5436abb9b820ff2359b9ee3c2c9baa3061e165b120f1a3eab80947f84527ce6ca491a89b9bb5bb6701798c168131d5b3eac187453d0e502bcbaa013f75504f564b80240d66c55b9e58064aeddabc7b7a04a2b4be681a6b10b26c334fd6aeaff5d92b6877253eb41a1a3cbdf88835613d27af6c8dc9f99d919b3b50080047f04211f80415d3db1034bd3384d400eca32aca75173367d63445e8adaa3b3d86b83ccf4a1bf16cf204c76e22d139ddeec424d1357b8a650349672fb51ff4f6e18929111f890ab726307b7332a7bd37c69425784a3f7782514257de717ad68ead47e588ca068fe4cd49db4e24f9e5c8bc3da53ae5a36705a5ca6b26ebfeb4267a44e30da684cc9f32e30a577ab5bd29fe05db084fbe6562e29823688106246c5b5a26d12a35836b4e3b8b66837807ae02a3b1a0ac6d50e0647c0942445fab16f1656083f5ccea12eae55b9ac36265f589707c89a0c187e0d0a038caa7063c3c94596737538b256998d8d28238915914b42e78d696e9cb7402ea6f35c1c6c32e28b7756ec5add7145a6b79edd2590dd5421981c4de6e5de40c6363a2d429126bf27aded5f80f27928d9ccbac92ca6ce652ed9d95e42565b8c94c065ede4433543eaf4569469e0b308d0a2f783b3fb57182fd10b644bb20ca83dc08158e3662957014e3ddf485e85f0bfd822229693496cba85a467e0373
  | 16=>0x89d68fa1f65b76cc1bfe035ef0941af5f08f1049bc7661a39c406d4b0819bad64a754d795bcdee4d2f23789e95edc6008d2121bcba2ef98fae6b451853ea83a281d01c4cd0275860b955593f54ad7015215f7b6a1bd299aaca4095c976c94d5750149a48dfebaab9dbb126762e473e9a29cd184091e0108e04900886d2fedd668718c39bd986f91e1fab9494dd780af3a28b1861157306d99630b021b11ca1326ba145a3f656aab072c4ec0139750d419ffba747b131bdb57302726335a1e3ee7d5bece28ed50efc1f3d32521e4a545c53e4c962d77b85ad9ff88c0d811128de8d17e7e8247d7e1ab61126b684a39972b0d411a714bbe1645875f5def195a6d6661a0ad1f2d13c97ecb2205664fa8a618664afc007612e331a1ab4c75f9b5c7ea4f86c393ed10dd82aef0d661fa0b4178bd93736f3443f244628da671b40bf473ca545f5db298e7b969334c071761a177945359d4836f294efa36f370629b8adec7ffba6d93fc439d427e029040eeeeeab25f43c63a2737c6ce7e314c00d2475dfa4b329e2cee4324556400708206860bca1e9fe97ba0c86e626b7b4ce9d30bb5176ec83a962eacfa7ff317d21977b67e9695b18703f92be3e9fc11bf5048f260b3b13ee700e5bcea8653f2630084316dd1bd1ddcdcf832333b6bffed0256e9645cc38e8d6fe1cc4e6073e8a9a2b6fa3c47dbadc84402679960511414eddd8ed5e0464b285e7e80a9ae18e9e27d0d2883ce8b90122234b6bee66fb95efee6920dc637b66f73bb19e6ab09af72dadfcd45f25adbf4aa2f6dbb19a4e3feaea17ac33d2ef2b982325fc2b1bfe78062deca688998304df137d15ffe3477c95836534eb3bc391f00bdd03b6ec85f94a9ab2e358104fd2bca161e66c1c8e43f37fcc25273a61f2c94a79e2b95ce51aab341f96de79b56108b0320be532fa1bda29c8e08220bc272885c336952e358a35d2f2c084ce5cd4297687e7e21c16a4319301a198e19cec12ed872f33b094a60ffaa07a6578a390bb22b26a1f53be72a16cdc6833fa41232c891663b5c96343bf41fb06d92ad0b0813f81782b4045b85f969d7be6d5cf38a8298c2a2c46c27238a37b145a152d1f06b05d2233b03d06f90a62fd30732c74f4e396a897049fb61671bf3e3ea5ac938fc3e153c4d04f69fe2c3a3ebf1d7e2ec7513cc33308645c958d0a03ba6e60ad1de53cce06d02aa93aba06d0248becf2e8d60a55eb4454a07430710a09186e73277833b0048b65c23519322cd67d0c97ef5e2595d5489eaa117e3a612d05c6deb24bd5046e81a88590948056b892a5b53bddaedd61daf84cb32fa8837b5fe825f40b6956035be19c2c24b1de92fa82a6475a54991da6a8edd79247d742f1cd6dd7dbf7f73abf51c7142ebbb4b2ee3884372e6af9f2e9a623cbc9a2d8c0f8cc5935655c114a86848fbd79578c
  | 17=>0xac1a5074fa80ccd123d03639966d6b02177e59acb05b4a380de2abf67b3fe7aa83afe2fb0506fb8baf655bc708dc078d4daa8f9b8642dc1fa69949224543f7df3c0e06533452460359b331b71051c6af739e421398c96159ac43d416f64482cd49ac1fc3bba98c3ac71f336fa432944eb06b4db96caba5014e57e4a4571c070dd4d8d27e930b736fde65c3ee35d622f10b213f1c0aeab0e93639baeec595fce9deb68fb0dad2fa4a09cb2b9b8cbdd12ccd5cbe22a98a9a0f0157eda7e247203a115ed03f9daf9652ab211b1084e0a87c6c0ef4dc3fe572b9fc8a01fe9bc50739fe67c2be94e18ea9ce24c161a0764ec96f2fb11c7c863cd7b4df6b64a2ccc25c52f6dee6dd8e71d32c349f707a8b4a4fe6ad5f36525d6e6e4b2aff7787a88afd4ba04558c9c58b99e0ebaad8dd6b08429534c9087eba590540b4399ecfb4328b8fd67bfe1c801edf8e47dcedae877ce58367da7c781e049929facf072a7552fcf2101d93929b78a992120ff79d4c173bcf9443f77408723186e51808a953e743d1342be4beb346e9fe08a4e293a6a2a77a03c6211b9c6c9bd21130b75c576d0556fd9f9657a35a55f52cbefefa37677163b57becf203f3322a4403744b3611e9c85ad822618c0ddd2406b0afc1833881686e88ec52164805e90f0ccf5e6cd1011a3a3bd48f2dd4ccd66242024ba6621cd27a22b3dfb3188fc8716a41b3a3b5ac64bddbea9074692c898ac13fb0e8f07c39fd0d23d7558b7703fa96fa553330a66ea9d6a7d3a539d7237d5a2df1177fef7c18c57ea447de7e5754dd02b064af44e021d2639de7c292f105d27a1a75981ceaebb4736633b2b0ea871eada205593d3137f703fcc37733f6444005bee7aad32deabda75908189d1bcaa229736c4ff858d988700534468623ffeae33991040507dad8d667259379f920e286098334277738498878eca1b0a275797e413c8795af5b060248d37b9df58129b6753b46698f514bcd73d1e7fe8920f8856fef0fcc9509f587e88bb7edc704a76a0d09510c296b2f74d7743596acae9a85b275020b019697bab828f5fa3704752e4ee63fad00cc5f6eaf6b8f65bb095afee3610c135c044ce08c98c4bcdad055af38cd3f46c94878651ab5c2d7241da63d448d2061e0f11827f66e740b9fb27da8682584ce5104d4a946515b0b4e60745b34c230bbcff6e1715d0852f1fcb1580469a63b7f7c6d66ef7847b17c8caba38da10163df10eda7d378dea08bfb227663733f45454c1893d7f04b2d88a90190da2793e57f4b54d1624a83c39a6b11d25862ee24837565beda85ac8abdb07b6a7a8bac87c64fe8793d70ad651b2d62a363512188c789a35c0e94615229c0eb55067c25b72f5a921b853d8847e62c71467556a82c65b43cdb5528f427451acb662aa5ac634dd78904eb98b37896865a37c523f0d0b5
  | 18=>0xbadac61c2930f598588d37c993215f0258e39f76b1ecad1ae14210398742695fef0871a0710b2ffadfd6c65ca7c9701a35266bde416766a7bc382e6c9028c14af5b97e4bbc192e032dd0cb4aea0244b966b407e90006c48737c2089fcc9a5fa9a98043bb2567049326815d7a1c3aa29b311215732c226829c33590e167b060f64030e281fb699e2a726e7feac5a293b1f44199e570d90b712e264622e7ccda4f5ebacc807564d003d2549935f462388f4d6c53c52fdf57cad2549bd2c2280c73281647e78c9e5060e0948a1c25dccb9f079177b27e2b7104265cab9bc3b0513964a0b21e357ca852b42bc775fd4d7cca0a408c3684326179107641d47ae176efb8aa22898ed4fd1dc61961633867e0ae98e53d0de314774066c047a5429519e0284dd6c53d4057ca840d09d9c45907da6b34a21b745a12104102e9c357b0971d1ce5228c711eded0439b9ba83a79590d9f403efeb4357084fbf022674770778f623a990dbc1e590a8e99eda44c14078153ea77470dc365771b7763b16158372a1037212ad6aafbc410e2a2397045b18a43c96e49ffd448f92ddecfd19627cc4021453c694a366645ec9631ee3d9cca73984adfe81170127cdc813195dc7a652a5900b3447c7b510a47487fbba82008927253a2d33ece6c45ef87fb1c88c466b08a3beb85fe6f6d86652488df433562dc7845ecb111d6b8c459c3a2b06e47226690b8f76055d91ec4b735a5779446796c5ca78dec69168656ae85bd33295f544a9278d52147807fc040ee8b31575b92a22de0b0e50404a22757c18ba281b2ab408f9cc66375d543d944d5ffaa4d8913a4ff36d0fd613475eedc88b1f33cb57097c0244e8372fb10459998ab89788d57b35e5be6babeb496a62a4340ed4d81985fa24687e2450d6e1ac4833f06f7306f51faa36a0821403b182d7050e3f93081e8e89434942d1a8821c4b9eb9c98f1d603931facb9444acf29f560955034a9104ccf8649be4fb57cf61663803cf015213b7df23add77db67526889dfa7b27ee30aa1a2edd3a3601e6c6e08ba2644fc5c79ecb2ce7d09f2d8205a194a8c744ed97bd727e785757ef7b41a82f099ba1761650ca425d15938cc5ecf1fd73c0a7d33d3bd22230f4c3e33418b95004f67660e9fd5a5e7792d1d0627904274b2433eb92527ca02b75c3727c24e62c140dad2183c0ff6d65bfa6b8cbb621653f8c2d20f58f80aef5d4719ccf5f670ed383ca72cf0a661a6527b49ca3e63f6f36b70166a3599030366735610b23babea9ce3f5dad989de08cc77c7fbb2f22bd777659d55e21c0c464848a4319fd2a7d8be77979ac28af0d7725545a9847f9c9cf004f89d86eb33603ab51de07ad6359a610f37b7249050ed70004b0b0fa1e24845b21df106a23ee90163258a8765c940cf0c9498436def28d2f204a89a0467d0181785a344
  | 19=>0x9fbf12ac442e3b050695a652ae6c1a031ae34f8176d63edb72b10c5769a40c2c957a7a0a3474503c3b9dbe39fd9f2e78f7d5485f097d131aa6cbd68f80dd14f1de13e3ac47087009602b4bba47f043849fcea4e5f8c9a532c3a1ea9df335a5158da4138d07c6e9ee63facc52b07cc242c022b555c41aa00380b8c3bf1c26fc246a0bc4c6900b4e072d7b822d8f0f36fe1a3e882a3e9f6f1a46ead0219073662530512667fdd6b436b562cb5a8753f4f55d85b57e54b281d0ab4ec5c143f76cc035c306e20307c04ffcf764dadc56ce79978127414b4c8bd78645db443364483b28ead57cf56d5eafdc9d656ab914fc5b3641badc2c058d09fc19ad87a8f3164adec321414e3d2969e93d0fc0bca0e2f2e91465b4d2db7d3a0539d7f5ccd0fd362c40aea55f469f509bbaa7874ebcdfb266a08634e667e0a342d51e98aef386182cf4f86d5e5ab3004a11bbd7a0b951636ac7d2a9d628a62c417e80990bcf05a00bea0db4f0576a1b6a1529655b949c56db9f9cc3aa06e3cbccf39ea0e5ace3dc1f18daad1b28a0a4421e6de1886a5d90136e44495e0235177574eb5c2d77052f4fd9a4b4b1d8b898ff2c073bdac8474521a213c289ea0bc81ecc1dd2357ea05928142d02b8e5660d2e827f4da0bf342035d0ee00286b504a6493b8b91189ddae5932d78ebd221cf53f47a52d609a0cabf397fe109eddf6a7bc05e7e2125db7648a8006c652b2642b4a8ef910d9a875714ae2155603e65d2ebc327230493054b74eb22b7223b4393f91d849bd4392e6f0c8159c48a3c8d156c1ec58fe90c3b59bcf984dfb1969ece79cd90aebf1104dbf2056a54abae8db60bcc2f77c3095e188997a927f787ab81b6a13babacc5ac5877e0c2328af8e293f4892bf13487d273fcdcfde3a6c0a8195890955281de81f375336079c4ae63fa46643cbc93c8edc176d9b90d67d303cc6e15e3b83450d6ad8faf8baebd4a3398fcbcc77a4e174419a2cc874d2ccffd8b93a3abd7bf55427b81ef8c65e7335f638e859bd5eb2b8537df04140b733cfd646aaef0c02c018d16aff21f32a9fc4747a7e35ab468b9f7d39f9f53921afd08bdba1eaac74f76810344fc54d08ed059ac3c0d6490257b234cdaee9ddffe38e7081fdd2892840c166edb47a03f3f3ffbca42dd1c06f09ac5cf789a6b6f75afe7824f3863f7d4e43f075363e09e5cea2c1d73967f5f9fa012b7ca0dd8b48512e0a3d8d759fcbbf41fe3b9d1cbe479b80a998bf738e6780be34e51b1d27586bc583ba3ba3a9cd169fa65f726a56da4f240ab4b261bc06d26b1cbe8ae2f9f1c8dc67894d64b8a46f4942d07d8cc788cc79cb6e42256de8079985c5825a95f003de154e51d8ba979dc66dca1fb0d8e62dd813cf0467f1ded1471f7a52d7084ef98d547d8ba57fdf0b11dfaa701dee2b89507de5a96e6a957af8a382
  | 20=>0xdbb35d84dafd6b055d8c9ebcf2385ecb12d219ce367bff2fd8412fa00c1065579d6cba2d2faac926a35d4af668bf7b29528a412a7873a248d53349aeccb2ccf04575dd9be03188b8399b3a951c96ead3c4abb63f6d65b87f6e3e66ffa64f052d1ded85ded9d55e02a6c0af7db272fe1b66a35488a33c5c257d6a13eeae1a4d80f843c53935a22d0f9bd90148268eea9c69e5c3c48f72e1a651e63d6e45f83cff98b84e5b06d5a6289878f0e062e8d8db1338846f7322fe8565fc4036509d93846fea16e483804bea8b78d199ceaddcc0e006f0177a77ab92ab1bda6f3cb7911e8b9f9f3a6899a96c27626d3784e09880c708ca9960321ff737944191751b41a5da823fcbc3ca8f27a1f12482824fa1417dd19a5d2aa72baae5a5723cb1346a89e5a9fd616696c3e3a72807159c6135d826e77154640879153685f421e349c9a46518e41c0db26d2bf6f55abb94204511f3d6c01863b872ef2173f887ca9d720e5968b582955de175d7da1c86a89bfacda8eb1c0819393904d9601cf69740713ac1d3707e69478090b1cdcea8a2f8fce6df59b8569ebea5003dde5301aa334ea8135b059e9a4aec300a09105b6dca4e6458b1d773f8c9179bde39d1f0ee13597171857b139fe0798e85c8ea778914585a1773c979edd16245611159f4f3ec194c4cd89458f1a803d1558040b64b4b19f25522eb5ec4c2186000d833a54102294ab95d4d01b8cb646e9db363028d96e2d3302172c966089a23f6f5237a6fc4cce5f63fc76e098c666a20f3d147564928a16e3d1a0b966502cd32b49aa2f1033a4c2f7982958099e4865d1a49c2881260aae1aa352a9854ce613a0053cb361d7482530d4685a707db55537d1f2b84e64edc69444f9980f3c23ca5765a819dd8fdcd9962100e7ec464cce932e7d2e132c7b1fe03d250d1b97ee2c1dc02bbe83b6a311caf78b2e0ce421e0021e37ad2ca2df79e8306d1bee6cfd178a60784c5c75082ef3b578cde4bb714b05a22fe0684aca6d56d87691c52949747006c166d684221e6bcf695030f85a9951db2124ae48389afe17934a45bcc49b1a0b28bf58923b6410ff3e43c9718060097c31f1b16bb8277bb32f42ff40dc02cfebe574cc63f64efb6099bd1e9d63f3f48378d081c21f2277e7e7a8dde25063d281d6053617966839670f1ffecaa3bcb89d6ae847786861afb9e945805909abc8fdaf6f25898f9e692b40c18d9d63ab81b04c875405d9ec7e71a21ae5b8d149be8d8f907826cc965a1bfe0b856ed61b5fd543c4ad56b3c7b525eed811a6596eb65c00bab16df14b5591a431b711f95ae060b99f55a97fdb277d2b52c2dc963f823186c501d5cc2a9a07047df4f01768d5568c9ea150e5f37bc6e14cc6ab2a0497b77cb6690d4d98464b7d766374af2afb53546e0fee5abe82a17a77d74cc7c828dce2328385954
  | 21=>0x88544c000ba810108109e8000008203a2000c800101ab008d844900049b03c5800008001b8180219e834000060002c082400601060d81c38140c04019808200001e0100030b8e80068ac202803e23110a4289ca0000020280850959000008caa50101318d28000a0840828039800007e40a06178101aa9280050180120740140080048006c0020005864105c7854000a2969c00b81a84c46d2b03c009834002ca000252170f8c028201c48001829c8601800280000280a981548a0200c1021300400a029103894a8001030a00000381800008c84a87c20307500181000e0004800422000006d98306064002880c058008809084818385c01a01000c800307898380820005400000ad8284d184450103ed0d83438c0d800789098000001400810194808782c00080850240008f030181c3030142060080c00b800e8041028e012f00028001068789000c000100850007858b8192810010884e800a07c187708180000286c30d800302058003008300818480000645c1008544c28332800182028006844295800386920a010303c349188e00018082000080038387000382c00013148001024000008081f18081438b00010283000181001aa301072582978000c1804282b7fbedeef375b9dc6df6db5da6cb63b0d7eb759abd56a751a7d369749a3d0e833f9ccde6b3398cbe5b2993c8e431f8dc662f1589c461f0d85c260f0380bfdf2f77abcde2ef76ba5cee370b7db2d76ab4da2cf66b1d86c15faf576b95bad566b157ab556a953a9546a14fa7536994ba55269147a35168943a1506813f9f4f6793b9d4e671379b4d66933994c6612f96cb2572a94ca24f2692c9247219047e3d1d8e46e35198c45e2d158a44e25118843e1d0b85426110783416070280c01fefe7ebf1f6fa7cbe1eef67abd1e6ef773b1d6ea73b99cae36fb79badc6db69b2d86bb59aad3693459ece65b2992c76330d84c15faf976ba5cadd6cb3592c55eab53a8d3e9d4da5d2a9347a39168a44a1d068240a00fe7e3d9e8f277399c8e26b3398cbe5e2d95ca64f2712c94492390c8441200fc7637198bc5a2b1388c44210f86c2e130782c0e030000250ae4053374251732a0249403cd9e9899ff7d3ae33fd177580e693a69000da91773a8bf1660fd2846c9680eead478a3717050cdb42aa3b64d23639060b20d2787cdb53c5cb5e79d150416d509e5214b6d4ac95f4e455b39a6c46f8c46ef94a78d184a120555114fe49754b6e2435f350d21b3db874f2475ffdec38ea1092adbb9ebf27043a3886399cdc468092c1c354b7941ebf18aeaeabb36d017ba8cf0e0b3db30693f3efeeb4eb4a62d50c3b669d198080033ec48e1f197530e352b9f531977fa744384438176ed282ca8ac88e9548edd19832f55d7c0b8016ad2cebaa60f301908d163b68a4f7531b8c8c59caaaf18eaf6
  | 22=>0x864c0185e80544c5b8010446000683c503448402cd82848f02400711058b2480040081c105000004828032270592800395bb8140050ea0830007188107000300c20e00429e840f85803b0083158e88430387c180198a8c010806874616ab940006c305118643840e931407801885c400054d8c0184d2119300045b0183c403839a00860342d805800302418500830081c7061781108181058025809b039c822580010d01800080048080014c150180c18040238c0007018a83838583058c86000000041602058ac000061e3f2c0b058808828a4282920009c18800028941811a88c40b0326051b05060e884807c0000024074186c60483802612138700031e000a01028645d399990540058604d803841a378018858504402303c182071f8800000342eb860102420cbb01c140c4800403800000718487350080008a850b918003ab000c2b801481108e048d0948d40188440012800180231c02810007d92386ac160108848080020401958100112c8746c38a8641b2008397880005c10080ba88801a800a01840570073704c09786844183c34300108300868180012002c20e800421950e1c0000148241c2031e83000501612b0f0e2e85198300c10d0482810a00401500030f028a800d40008cc1820c5c8bcb438b000ac000118a49c0094188cb0017800012084507c58b87402101a089078d9f86d500067880028009000133808d278305c54200030100008811001c04c442a4068500068283c103402d1e80349c0002e40241c8000e0000118206298140d9a20015804100001201001c859480022f8187c00d0101874780848006d635801181839981062e00a1890a8641908285c60f8f809b8039018896850540aa8a80842e07af0c04c2901a04000f02a3008387808500045d03cb11034002000a000602c28000880501080084000d05824b80041a81c1800606801600010e0148040582898002818080c000009f80004100818ac0040a4a831409c1800b89400b010200010000a50d8701018788c080010008488287c0075a0086c006548400051e00a3800785e50544c44080000d1728818180050103f78007a6018a079102158401008007008026058483010340001900048c010590818089800f8082d60241d0000154120580840125838100c38058b2028102808400000701010187408f800a0d02800386c3090e8686500200859e88840286169b800005dc018cb3ac018c021a8005520c84c442a303d217959084180002000083000003410005000281028202c24280000280030481828200898001030102010102830501c08b00817800d100000a804183828d0a818d800d880002060aca4d09c0018419940107094e09228008c8411e0682800102830424800007c10480011b0300074006c082848012800640848900000085c0818000208
  | 23=>0x8911b030c428bc180010b4ac58a49c94d08cb058eba1e8c098847c746eb0002066b0e05c54204c443c00603430102c002800241db8001400a82020380c380004084000013d494809352fb311892408491c580201173962110d04180009386a314898000020c8180030fc40d800b800f4f8ece420d8dcd458ccc75002c0bc490238b4ac00209042b00000000188004198084ad0a49c948c10328180d08401187c746ce830645c5508c088c0004c684410183c29392808342c2024301c20140c02190804fc080800f50802e2c800eed801a020e40030021852f218dcd40000c80800632051e8015030205818cc30c4c860bcb4ac2848a41898385801509c80000158d820d0948ee8f0840008200870a838180090f8f8116818095bb07e60746e38f0187083b80064385c54d82800084f4045c03c34d82c24501c14a0080cb8ab5828a804401049524892c008ece5d0dcb8004808d4cc3028c5d09011b2c80008883818be3060b440ac4890002000a4401808004111d07228189c08948d3949a0800030088400884b50107c746c645c00602820586058542b607bd84c0140c9fbc86058104422783c342c0800a024b0101058b8501c15f02b500c03984848102219b10007a009251dd2882115990c0904fc00082b7808d070f5000860ecb01808a03818e4df0959101860d761110899f098cd3000c418bd00b4d0aca518b2c9d89d814000580094008f30308423ea8030a0107c481074d86df03060645c90544cb84410b02098003ca85050342c2480e8281c00d80814197830080c04082032180001315bd000cc5890c608bcb408200049501808006918ac00a781c9500038d031089c289480c8400801d81822c03a784009180000a08c4022a885783849d8c028785a12f8487c18024875686c9998480170645d0990203054404e0040442b5000183c6020e821f009f800342c000025381ca815082000a873391a68180ce078040940093408312d251d14010d5850000893da9904081a1008fcf418ec0139fa8808485841f000e400911128dc20480870d4cc80c4b0bcb4a9d8d810d828ac2000a49c68000094008c10847c7520480830100010006c296800d92138013af000644001484828101ac05c4800d8544c443c0000b8304030342cd378241c14000c0004980120082060cc3820000098c420bcb50800ac10a438182810c0100840083849e09c94b01018388f1078187010108809d084d3d108c87ce810a82000587650703000f06c582818e06401485c1a70540038001810016050427891a04c10084461a83d18611122b83418002831085158ca18502ca0802440c01c588814900c90180410c4304800bc9008b40000ac10200ab8000018a6889cf858948c00844803f83800f048709009702011c8707d80012802e80018c859b87550106d009858
  | 24=>0xc0ccc3dd69241fb27500c7021dd8102193f15e3a1d21480aea68b420d820d46b5a0dcbf043192e8205c837685e887125e3f6f4de8a0238b0717844b977a00af3a38b4603285b103edbd50fd4c4d032a095027a481347d54a2cc9f5028514b504ce50275d04330e70f0403f90b2451c1e72c3cf68548c0d426d24299571e17747c31884c960174aa2a504180856db811786f40a002d008b14a80927c84b7a13140a304bd6f5519d352026ca9612c889b74e1f8d7fac08f0380fe803061980a35e75468d0d86f9922802297f5033d9d852509c1500213f699502207f018c02fd6bf4ea144e2c120762784f869469f955a6d94b6f79a880f34d5a8f1917f52547f976b1e65027c8435861a036b106406ab00990ddce5688961098b5e1771ff91c674caedafa8b96e2c801d96c5915cd4e4d10d3ccda324b3280851d45f1403a0901100004c17450396d65595d5429982830786a114c014678f93d352d2420391cf02915690c900001040088fcf43100ece4a800dc010003395000d720ccc498e0bc780000b02000b4ac0318a49c100094c08c92b8988423c0f0587cc0f2901819b850746c64005c4854104c6840101844083c083b000835082e70241c1400400c00400408704820099508f0498e51857d7479a16f880041655c40582955c14e8070b144584011913cf1413428d008392d251c880169150d042800fcf47800000002b8ece400dcd418b03150ccc7d8bcb4021019e0ad08a49c94f82002488c84487d00746fd866705e5a3af1d0544c00445810003d78420834282c241c15886003d808500c040159397c28802174b8d96dc96488915d54014c0019453c002951e9346008012c481924591f40511402d8000079110fa104fc00f4801039a8ece4dcd410ccca983058c62120e85810f8bcb400aca4109c94583020088c1bf8101010847c755820286c794065605c544c443c0a290037802c2470a113a8781d6014f8000c399004097408016c480001f1655cc073580019554d44013c60213430201ab000c9b8b12ce1251d15f10d04fcf5201078ece40858c8dc60d4cd1803701228c46020a8bc00b4ad10a681901908001ac20312c09c98944838008d20847c08746c67c85c544c4410503cf80036d88008002c24082848004130001c15500e9004b00000809831b13818a9315d5458794d440818100009080110e93c0134412d251d14010c301021132904a000fcf67869085090ec00e4dcd460ccc4bcb4afa13020a400f0009c8a2894288c688086707c2af8746c280980645c0230a0013060544c60400118f0284409903c3400f8002f9810c0f0240808001c1512580c1880296b600409f0004802980b037936e0792d2640211808411d781010308059150d04d850fcf6182000007998ec00e4001020d18000000ad0a840dd897018d508cc9030
  | 25=>0x4b533e5c8c131203507543000588c420390ac0054010d04ac1e7022c15713ec3e90e240fc6e542271f30f1e184409f153022f02b81bd13e608505c0bf60d600b5101008b096c23f453dcea2c8dd6551cc154135c3370844287216011c42585560b6427302780ae03e040002e20fb147410a0329855536809661e816411040e60348bc7103d97111c445d02b422c0b9421e4f5009304c03192b0063e17a40aa0238198035426f44e81911d0dbfb145d01f03cc17b07340810c7c0c70a352c2241c0b8089d5bc021c0804e14ab974742d1499cbcc0958bab04a996332107f806940e103c165e09145fb0b7200c032a029059c0df88f216d14ec0b706c0092658843f04ce51002500ee8d5808b02ec19a11682d2176811519d80cc5f796914ce023a02264337d980ff88d9f3404081494d501e4037819417b40fd32d44995b601e604641760c218c002dc17a232d7ea020412d037cfd102f1cda65641a8780d3a7046c1dc0e7411042c8228494d7151978fbe38f40e55db40892e280f703c054c42485178920310687c4016ebc09f1120109695025304180e302640a2567c08f2898ebc0d78d6303c141078b15f204f44a0124e3a90baa4d50f1c41770f8398164417402c839c834d4d9796037b05b9324052d9173de927903c813203e024d10f46e02ad04728d5814883c14e91e045bc06b00d305250f63b2c2ea15780b417ac084022c1b16d8014821bc1b8035909002306051630778044d06906f80f565f80dc7cd18c104ecc6b612009515a80e302cc09c674039a04e58fb7b1e0545e09e16024c18a0239fa17bf1c789355723029d65639680be361c0e01c418d936a640294c810a03213d102324b502a603885b8e7370bc1a75ac118e07740fd02e421a03401ce499c83e02a960c07f4da518755d0022ce2d8a30084028022509481e3067c0aa5f7da6e02dc0a173d01083bec24271186a37c2550a32700970245b7d9018be7711c3c73b0013d8eacd4803002d90658c811fcc0ed71040f4022487313740b902b4f11727c483913250106e00bd40744ce04e00bd6555ce5035008f761c0e303e812102bc0d60ea42e714d088987a40b906f409a77adb560ef808b451c0ad0259cb336f40bb023d2c20458dad3b6008c02e01f05c9810b0dad2e28e40c770cc008202390a4147010e0aa809302280b0233015c8cec09a78680bd0995c99063dec983248a808500c580bcf2a04fc082040878a47d40ae033972b53e00b90c44102025c3ab057c0c9358cc3b6b156267dd4d7f2f2c08051d519291093de6bc808320c9b6716d417d126c14b86dc0d286adb8a044009d7f05c659374f9a721c98603ac0935828d9b0228d404b14a0c36a0c356d2471e594c3a6025d99a71d5830236199802341722e48dab17ddc1894101390368daf0b38af884b20db93ad16
  | _=>0
def gbK8:Nat→Nat
  | 0=>0xfa3fe0cde5bfd571b2787fa6ab5a6b97c192c382b7ab75306cbf1a1b761ca8661ddb53a82f008ddf6e6a8c8563b1e2636620e5e570c8136057fc5ad0e312b5fefb80d049f225945df5fddf2f86f75dda4a5fbb0f96752dc51e1c09b0659d05836219bc9d971b0885d67e71ac4bf12e8d76dd8c6e15efd802c0be99d982cabcace866188dee356b8d8139dded5ae2e8da6f519984d02537f54fb33cf64b992150131ed5d70f383ac3b9641410a454f1987e25e11c5afa467fead879780f600784431297acfcd24162782dcbf82d2744c18d3d0ddd90efecb008e7dddfb6d7e758d3e7463eab125d833532390dc28dea538416acce4f2fb7a2b38b4ea86d884cac29738a9dad90e9f8a6b5be49783ec65d04ffb79b5f4170ce6c4bcbea55f36688a7a8752213934f7dbd2ea814e2ef619e9563ffb8101db7fd1f528922131d7328c1b8e0051b706c3af478d6a90025f2cd5be95b250d17bf7254461da0d4844fc18be451efebe5231faf81ab1cddbe52f54790b0cc99a2a55fe6172779161e666d19e662d0cd680dfdefc8271e6a05bc1dd64159f7a1d48eb404f57ca12f2e9bbab483b3f11a080595fc26ee8b924ccb6f1d077ae3348248df25f69a92599e7fbaff92d32666934480d746c5c017853135f2a4738fba3ead26feb7cb5c161e50ba58627a33548c8c367a21b1f1e3ed263543dac128f9c5e88e9659fa8c6aad51a57c6900d1349ec8e628a319aa7a7ef606280da39f0dc4b3c999492b68b467fbb11d14c671fab3986b94a145983c67d552ee0ceb1c9db9b92cc957ff354c95a4f4b118a91aa1d8d071616e9d86938c7961c073969e40d49a806243d24106b1650ecb01c70cb9c76ea17235a93fc5766995773d3401386c2754a903a858b6a43e2bcd722d94cf9548c7e2c2807697fe11d76e2da9096e4065b319a6475f43491596b9dd2ca3c07a89aaa54e83799cee64566a27b19e187f8640da69677d2068170b4135ebde3980bd25b235d27a599e8e199da8f6869c84858fcce9707f98637c1204a7799bc9ea66b5d3e27b699bc11c4db12ee5e3016457acb263e49c404fb678eae751529fe5ba264c5cb2bae216e57ca75c0bc09cd014a653641924a52eaf3bc4bab36132c23c73b83495277cad4ba1f8e0f43971e6f711c7ccf5270e34ae64be68ce2860dbf5b5a66bf500220fbc2e3b23b48ec1d56677d4cb0c055c9608fcb0accfb1e81da68722d113fa0fbb5bd17368fdafff90f49bb525cc7bc651c9473f054d4b93540e5607f44f1cdf718c430014bca0a2fd96141b41f8f44bb6b5b597e4a17d68db43c76a613810b4874a50ce7e382117c5736142282971897ec5b5ecba422428bb95440db037a39384c111c65c59295c7d0a0ad890893bd6687426c5aab4ca98fe364883ee11f44d5067876972f03d08c2ae19a83651cad600b491
  | 1=>0xff46eec1c87cc8e74aeee0cbab9f7c5f9098f865f0b890a104e9270ae7d0f663bc13421d9f71810332683ed40e7ee79c4345062f13fdc6a761b5cf5facab06d7d81db2be31ebb694929c08221b1838759ec66bff9bce8256e04a7b85d44aca91f63a5a8a80f163ae4d0f1205b1a12b3be422ba5dd61ade8741577a4986af8cdcde99d020d3b9075749dfbcb8c1534899cfc329533930d615bbc3d66b998d1a6e082210714f6a797550ba049283ac4dd3e184b982d4a2eb6c4fe807f55d7a37044b1cecbb7f53c88c540aeed576f6c67eafa88440c6f7df2a87c4376adb0cf42641ea43cb14eac85c7e54a61efcfc5e89217bcb5a1ae1719605c63202d7965d450f0c5363827465086d06d0b978ebb4ad2208731bdc208fe0a69857058d53985f76b7ea970cf76500df52b9d870d7ffc16c0bb5ea9dbc8a3c8802d8781eaf6f94fe3da89108d0dad97439ffe8e7d0baac28fa6a3e3de38b8955a03adf0f447558f92c7ced345b17d4cd589218fd25f2684154795245c09bffab7c80a72fa14f0566e36833f3e7902c5a3a5242c9dc49b6d63cfc80c544161d8529489c160c1f6acbee212a6d2401a2e35842a4445c7fad2f7b49a55427751d238e4dcaeee0e130ffbd3289b3ea552de905c6fb65001ae81da8b76380377bfdef87c9565e8de0a6186dfd8d62e8f7b72aee8c14835fc99cda4e24b44dc4aa5fcbc777e43e2ae6c937bfe399c6cfa2c5e163ffa4635f48520f13a1a53b29db8e36ed6fdeb5e1333592a76740a392feb12ed585306e47b96fdf640390e37b1de3ed72f6440ef44910de978fcdc1652a59a09fa451e2c72aca57fd458bd358f9861d8cd112ec2a2655878723a66946fdcfa1717fff9df8fb479d05f1ae39ac3d42abb888c608a092e40dd42f888b4a0909fad3b97d4d695e7269b96ad026f3b0c6e5643184cb024d98838d74bc693b98e268f8a26a5509f2c906cc03473525ee0df325220f7d562ca643f4bf57654d20f5849f324755a6b427dd5f4a9c1dc12ca5363bbdd6b9c3008f3ee8d695485247d38649a45a4986e29ef40659e4307959bdd2452830387bf9a308277fefb9067e8b2d1c9e1ec6d71fca90012080619c447c07d18fdaa69ce1e2022e8a904cbfbc77605f6396b08dbd6a3f78a383f8a4da00c93c5c2e0e95022e5656a92e5aa3e202e74f699aafbe83e22c6702b10fd22708f58fd88f51a4be9eff523a7a63ff6253d38dc259895c47a071d858fdd8a62c0ab9c8fac6a36350eb46024c0adb57bbf597ea963062807207e2285e143422ce862c292811f43816765f96be03e7ca9581c45d80274fde406b7079a2ca773f24d3b5a6cea63573dd1665190580be19f7ff1830fb222166a8a358076f8ff3e0ee8f8549b0381e19c9f9baf0f74c4a36e78b7633cb1c011f63b934fb61d9a19c6a2d9420e2ee065162a0
  | 2=>0xfdd95e65391c85211c45d9cabb3bb8bb517ca15c0d21ba75a775a4bc7617f11fd1ea6e88f580410f0b0ed5d29ef60f7565dff0ea755e62f465b58c2fd6c7506b027003baec386c788ad6f4ce3f93bc705e14fba24f0823fa8f8186f83c79196f620bd0cc7efc7d3c471982ac557ea5899df4b58c2d8e7504d8d2b7c40cf4e13fecf393cdd7d9f07e66683f298b85da8c0673aadb544e8691ad7170d6328f6aaf308fafd738f34b13080d7495580b649454f86b70e975dc465c26ccd6aac499831b965b746713bbf66ca73c1366a81c7ac1cae1964daa79a055b5b0c0c239a9d7294882a77dd519ebd76a1fa10a00b2830cb910feef8cc93f3c0d440566f875ab62319d1cab3a4dbfd07b3d32838960a767c8819f8a88a79d0eeb10c0d5e92a9f72968db330264698d877331a4797b2322a6d52619ffd0e3534b0d39ca2b8bd73045383cd1a7a904bcd73a2fed448d22d7086c00cd6e0fed4d06c968e0a68f59f9966c7163d651cb0de14c60f48c3eafe6a2e1d35d0ad40be91a8f635420f2460947f77e644d4ac68c15b15ccc5a5c1fd076598a5b2984288a702b102397df3262812df143e660d2bf655926ca5e86f3b8def1d4a91bb2ace046609330b7da81375ab5b167986763dc1f97151c043e4729f0732eb7ad8332c9bec938cb0fda4cf5a94403a280ebb1c46c476a3a26ba6a60cc07d8b889e3f0295e089998217050b1d4d2465723195532e1ef516b0de7bf252f0a7cb9f361c78ac8e476e7ac7657cafb99e512265bddbea8fdf67756cd9eee1a83656d5e482d16364ce2e5a358f9ff3d50a3578f783e984d5c24a0d5ca262c63f9429f45e3c8bd3cda16c4d31939910f78bbf930d8a27fa933ef01e08b1a64e5f5cfdcd46ac1e52c42d9d55ae4351ee3f88f6011f0638eb02ee92291c94ee1186ff3e85c9351b2f9c9741e3c50af5ec5c02464f6c78f58c779b43aa8a9bc235006ec1c8bb83917c5f791204f436cba2d078cc43b01446af9779b20a960926912cb7186a71369a77a4ac2cf9bc6c4240c6c4d80ac71897c4b8a685e48ea8b41dc91f88177192e0c80dd3ecd7a5f10b3ab596f860110f5614956e5c599b72f11f40be9a91efa4bf604ac07668576ad4db03d3ccb4e9902e21630a62d57579d5b2b2767961a62ff0af652123f1ccf6820b92cff928425a09d4e57603a44f73a2adca00f3238f38f326c059fa3dbcf5efafd1901c2be96ef5316325c696c5b7b449faddfb17edb0f00b14af2d8f5e4895da94da551016555f2f34582c74f5646391555e954ae7135cb3c284e9d1d67218524cb1103f26b0d307d3316bda26ed02fa4ce3b6be77599f4c3e3c79deef6d284ca869570db420207b40e16e9dbccd285b3f239e36a702e6fcb9c01848748f9f98bb5207568779630e41fbc210aa691a1a03a39739623f67b060f3fc2f617726
  | 3=>0xcb4fbb948f216838828d0a1c0cdbcaf3e5a677ad0919837aa1bd394e645777441dae16b5021baf40e3addfece19e212ef44665c4999b9a5e47590e4b5ec6a961c1c452f170386d9b5b2e5a54d9464fa273c58dd14865e67dbd50dd27fba25b29749f76f83d1bed5cdaccaef53c74bf2866326b5666e6dbc8b43e0ca6ce7695d15930a9c5f11c0ee4ed2806c12af00c9451b7ff046038a5ce01e39d40de937f840c2917669e9c4cba0f98340cb5088785d13670c1b56eb5be2fc5f2b129c9e2a6e3a0bf3f08db7ab198d7840a14e2bcfb4fecc88b49899d092866e38186e358e5bfc1a64159fc02a4c1c9005185dbc884c0fb5002d7062290c2621eae846688c27934fe8ebf66db9a884c8f77165738a1062fbd6c4814a4c94e093a45521cdce7053b04519741c6151ed4d45f89aa99ec919d9ba728d2f8c33231d8530e26a03be8ceb8253339d42bdb4a08b41fc08d4bc6403a92b7490dac3828a0be850de3c54c2d0e3d6953fc1631bd3e56654366656d8badda63eb61de648ff7aa86713826479da4645e9a6408b636f25e3eb36bf58be0923bffea2cc02baecb1ffbbf73389f00321cc18bf1ddfc4802fc09d48e3ed7cfe2e9d278df34f66caf1bb67a8612009bb616889f28913b0e030fa323bc8b0aca74b58c403833e51f21fc8b753e71ebc6d7d727aa9c9de04a8eaa2668cac086125cfbfb42b827fd7ec2f0e86a9f38dd6711a0bd4f83f3270b7b8c71e167ad7b15453bd3b9d01717020cb450286f315db9dbf3345f4ca8e78247df0cbfb54f553828e05ea3ef54136e1ce52e7d6bed109d6f6506f6f15c9f11bb1e6d4334e2aead1e92d62f095f591b8ee8e8a819745f94c9b45fae4149de848e5646b30c59eabd80ebf86b910d4c1f41cdb7a3a3e75cad895c4bbe83240514a42d96573ab958e5bc2a1f68d7bc228426f8d43a7c4734a7741ece233372c63d949fdd1de7637625ad02731f58b769acc37431f117688df7fe3c218f4201a1e0a441d8f2217d52505aad32ecfbae0e28f39ee65f0fb5b9f8bdc030002cf5ef65c25de279a80c5766fda59e326c36402fbea6c5cfa18605b184dacb5ff09cf3e8cc86faaa9a6c1d61e383a2c40044371fc6b506af587a84f4e738ec3c84d0462f86639161f7ff704c3cd91500ec7aaf6c7d17c3ad3c14c496c4ca7146d949f88ecb0c9a58b4059d8dd1ef8300ccfa9de05405236f9d7cf37b7245c51a2e7137d70db0a99c62ba7f7337277d98623581a9c109b5178c444256d3d15986687d1a92e9ab0228c922a2dfb460316d8061db5f5baa1c869af179473643a7a01e25c03213ea22e0922c634c059c60212849f9674a427b28d85349086f4171d16253796d1c2c01ca1a3be55ccec87a1c0427efef5ef566eecccfd12a0773659b663cbe437516809ae12bdca124b00c79ad4d82a9f75bcaeeeb0e
  | 4=>0x7023a45c15aeb13154929ea2e2ab22e8748b59034b6f041509503673dc1846c4352fb5f5a79babd94e70b9fe9abcce6956629d10e2bc482a54774a9d0e1690ae37595b861081a2d66faaf66ce019a71aa3660a12fadef7f2d1a47c01c2130174bda3c8b9058b52880e3e51cae458fbe1b21195bb60dbf618260cad68f3243a2df731bd60cd8a6c231817566e2851f350a7a7016cee13a601e18fc25e7cb0b2cabc5eea05d777a3193efc11cc145ddda04a65d84f16aeea3708f4e9ba6cbd172733a0f08c0aa8d2f255b1ed0d36f982570a22bf0d6747765547dec6b38f442e7ff8839aceded7d37e1ea4f9a3de16752cdd72cc6d16da213327c74e05add2af01fd82519fe969a0a9af4053752989587d40166271721f5c517f324761840fb8905380124771351aa4124c698ce61644d58fd73c4caa6f416de9cbf10279c93caf168102852c26c99b2f6d35e85a8ababa7815fd944a5e6d343c864063d62b46e0d7589433ddac1ecc4307800345b14b3a83271d56df441315905605ffdb48786554932657134124511889839c746dd377f19dc3eca8c2ad9ab4c329adbc4aed1548d3ae8674af2c788526f74e7a9f94cac2b7cadf215d08c18e09c624e18ed381ddd6792b9708e0c0c3b8b89421472961a3a66ca31273178ee59cbf1009dd5c6a2ecebcf7e37fcd66d12c1458056fe0d410c34b295f0ee249d2aa8c6663eeea5ed30837bb4da72287609fca66f57bd4070be071b3dc9ad836c237d86211619ecc418d4d28deaa8252284b92ad04f2b78d48d778e56ab81aae59857da078c873b88f5e6b1880d42c481dc1d66daf9041435c79d4c65d24ea5d93fe9ff3a24d38d197f9c2d9c149bfe47a72d16d65699830fb8c969de4a328bdea8b54dce03c62f79a8079e11e425feb59fe9964dfb40dbd3bec114ea4ecc18a2db5c9cf581b72a8773a415ee85fb3121b8a0d471cbd2ae79a4658b5f98bd110dff7f1b1459f5b706720a07866feeb27247121a173908488e6c8f6487b6022d447650b7a198a0cd06c55638f08b5f4d3a19bc094d79981d5ee8a0437bc9fa93cbef2dbe8667942a6627d632cd1c73f7b338a685c18217714bbe758eda1d8a9b4f8aa345312ff0e0eb3ee838047c6d2a4a7d0c2aeefc77aea346f1ddc00745d6471f42cc829def589a8fdb94bf8ff45ad6392fff6d79282f9fef7b9b5cc6a4b5ae70025490a64114cf644264aad950ac5f38f48e8880bad014a210b68e66266323417127b0c58919cdd8a2374c474e78119b5afeba4477dc112548fb07228a44a8d44777af48c9cb953a76ad6c15bea1531a6ec487a8e48267c1ebffac83f37c76552398a6d961d515e2ccc9df1d77861feaa04a41d88710480045d29a34f9ff2b7c874457c7a732671d014ff9e2db6ec9348ba37d6657f0719721edb1fc4ed32f38b85e616ab1936
  | 5=>0x1014495268a318ee78444bdd1dad0003c4f0b8abb851cc96dc63680713b28007df1acf4c7bbe66ed08a553cbe3d05e1eb6420fbd8152acccf2a6dfbc7d9dcee68f3570d007c6180f751cd07c58b02b21882d3351c198adc184024f5d6129fb7e0ff595c5dfce4691e0d37fd475eb9eb58653ecf3e5f39711de5c0e3b01a4ea4197d0ce31565778d3012f66af5ca50e54c24bcb6afaab3930a809396e66904c6d11d36045cc392ba4cec5a9d810c5f8adeb0c1c66f38f92c1db2ff6ffe1cee862cce804fd58638c48746484e9802dc3f281e58f066de923d86266e809765ddcc2f8cd1c198b7cddb66f0a644e139a7240d104a9b934c4499bb773682bdd1d43862de3323e31638b0ad3917b46d57d7792eca22a712c73e8eea99f9c705b24c270da81bc0675bdd74f4dbe0b91fd45e7b06e4d28b1d4ee81dd262f720d4b6b0f6a240287aee241aa73977b167d92c7f9b68261fb64b3857b4918ed921d36aadf508fac9a78782b8486b6a585d476f8aa5c367d2215fa513c6910a0a24a4ca46ccc27c9adc06116e03e92376f135a43870e5c3f3d53ad3b8b596ec53cb984b0d06a69e4a69ceb4134e174589bcd89cf93fcc5c5279ebc59940b36ac8f2dc0bec172315b980765dca5f51d4031aedca2cc09720abad4be64b1f0a70caf9dc234b3b30c9368c66d4b85a32bcdaa2f38bd7d6333bbaf193609acb39495605239c172805fcf6093aa03cd39eeee07394bdcab00883c039fe763c0557b55ac9c134dfb6cecb1b5f29d73063d81ed8a76409ead62c2ab72c5f171b4781d34d734900e01b43cce12a030d906e49db42c11dcc51bb75cd5a555d641ad0e3b9054adc02eb8990c08ddabefddab066fbf5e64ed6eca30a07f906186a7b4dd8a15284414071a614c0557fcdd415a4a2581275f23e89860bb8c142094cb23af12cfec7bfe5798f6b8f1de0e54cc4795d8a03998a0d1b326f187a967971b4aa64c764326408df205ac02fdf03537cb0093b57fc6baa69ac488345e3d80ff2e0ae5214675ac0845bda6eb1258d60e025683719e53c9f483bd52dfd077b0d10f9ec61748e1786abc128a80acde21b9e65b5f5384b61eecda29e79e9d3766f5c9c69e16c1208cb6b1669a27a73e5c23946298cbd7d65ec5a131e45d8a3f650f3a14d70c6e842611515700f0831cf8bc2d6d3b27a3d27421d9ae1f24ac333c4ddda086ef76e0223b83a97af275c73378a39413e3df906ca38023c0a715c127b71e47122b36480955502b87820783dd8851632845a19ba9469024bdd2b20436cbc748a180ee7b75fdf3b5899cf05677a1ba0d511a6bf3a85dd0fefed3b964e7bad84d7877112ccae4a9afea665bd385b1dcd094ca162754189e7e328e0c1167a86aa50f48321e20cd3146e5ee284ae98281fe48debd754c11d451ee5b454bbb171c1c15df5058926dbc71
  | 6=>0x7da15633bf3673bacb91fd22d6e299df9aa6394ca593c259cbe73ea4783b51967818611e8fb715784a378bb2c545e06b70520a7870187f35c1cce93cd3b44137e8e873ce61e7efc4262521e8c23b17fd5b3e752918554fced36b9c76eb98d985257f76f5ce8958d9163dd7752461ac151e50175a24998e7369e8c54e5247dde31da4ca176823f2af82f89ca37e17fd0857bc2bdde7b4b2b57ff048bd28c97dce1c9063d4a7915915ac3a90f3abbaca1f64d231f5a940bb28e3d7cce1141bd6ffbc732729b73022d3d8148d3aa9968fba982794b5513ce182cef95fc93767b39b8a0b507dc622c441d8902f9f0ce5c5f331e88979ffb181015530a3aa45312630fc4fb6a9a5c4b7417d0104cb8d5b2c25d2a60b7b3140ee5a6ab50d49ca7c884d493e3090fc987996f0f99c9e249e152387d53d901143574038b073d2f1dc3533f561806f28a1565720689a723e84f989c6999b0860b82ec0d68543fd19a2a60e09032fae63bb9247fbd15481d3bbf7d05371705328fa0b2d19d291428b82da34844e87a41cc4c5639439df1bbc98fb161f36ff489c92bc909d00d0a816b99afbce2f979d2722e70f1aa42245f06ba0140dd6deec70a8f120d5a672059c7e69495b620cd42532b8ae5a63fce4396a18525e9b31772707b55994c19f262b0a8b80843d7070cb7955b8ec0be846ad57bb9288e08910f2b0f850394c816f72f055533a7b78a3359849e399381df67eaa1dfefbbc95c1d596c329ad0d852cbccec0bfafc015e076c99281bc81c920ff5da4c5f8d5d2c03633b01d9970ec7bfa5a304f8a8caaa01129f86a1512c699cf6133cdb125b35dca100c2e90334508440dbc55daca9690c5582298432e140cc5e2b5ccd0db1323afa3832b60f0dbedaf95fda8ff9a8a75287aefcf0b5e514d1c66a1e93d9cb28ebe4cf9ee4b22c184b7abafa1e48b464d5b80b729c381ab232942acf9dbaa534dc700de783781b1acb93b7b8aff923425b5ea9ef975bc0ff26e20a5093e7872cca42399e84de8b42bc0c0aa8304e4480968a7256a79fee38758bc3ff6b299c18bc2fa73178fc998fac687648bf71278707d10287bf40bd8c36de4b21f2a80dea22b14ab0057f3f86fb421fe5377a2be0932a057656fd9e58babe73b4ef5dbd338e3462901895878c6591ac5194bfb17170ec3e1c387572a3577c9cdb55d573f4eb0dddebf8431e463ebf2c021f63e89da44d904dd6b6faccfebff88bc1a53ea654d57aeefab400624eb7f81858856823c43513fb5d937ba04140fe3d1c6809f0c87d7b429d6c04e7e8cb1fd8adbe707b4a711fd1fee7597ffb05fd486b79ecbd03b334698bd36d6ae8d0596662089bf1d727375362cca523037a22e4131ee18127865e5dc8fc775784671228c8092c6fc6905f718d9ce85aca9d9b4f946e0fcf1d403ab5feecb960124451c84
  | 7=>0xad6923c52817bb04378ea3905b80f6df7dad9cabfe96b42d91b975e04c32c4ac0844c912b80656d46c167ad9a3a11eb74a68515299a7615660a7bfd2eb6ab48ed08e584cef59ffb9258b73e51b051236960f686103afac0160357e558f674a2351e13ed3a053472d5f29051b7a5e1da8313c8729246e039d0438db717d8b2c549c682e68f85101cfdd2c0c91de62183aa1fa976381f2514f3960d93f6155ac1948377ae6f4263e70d4980349cb7ad1304c0aed4971b3776502ab34e7916aaf665710aa76c9c62210d8b08ceb9d6baa316fc1eb9c52f0a93bed821996b6a29b1c9692a656265ab34213e89b45f2cb221aabee4e05299997823d509a41d7274086881e90c03838b3fb1b166f39701f14a4377bc52839dc0b120b7db0c6f4c3a1c8008116a75efc4f99ed016b2873d708c4099104eadb014d03a26d9284962411f23b9ecd1005ed4f123762964bab1f0a43f41996b92f9ddafa15f91d8fef588139fd868b4f344b688ee71fcef2181b752f3a4818e129c8b17660eb43bcd2a0ce0308420a53dbc8c63351ed062ca870d3dab7f05bd59ad72bb8103e0501ed24dfa07d6d2e25d427dafeec3fdfabe6acafa2e862e5e709f483fdc01180746530a08324e79aba8cab0d22ee9dca8a42a50d43f0f34b995aca203afd12e10d614bf746c84761e39b4bb09901b5cdf8a1028da929148480985820732ffd2b325c9a47b7e3dc10b14b6bb06f9fa1a29615f70921f374aeeca471215afbd86e5c59168bff1e5d8e640cb213e14d9c564ff8b93b9709ead28a2ea4e20f1b44bdb1c2a4dfb54f23168443a312c890b17efcb370b60e868f7546f09747dff48d83dd80dd9f6a52b3f5fd389084e14029335bc13b26f06b1f62637d54cf6aa3461e4e60677ce3ae99661bab10e58ecd2cb82a6219b36f3a729702bb35e621a9a7485278630ccdecbec98a31f6f7609fbcd7cf37e9354f0f7dba46ee8a4167e6ffdba819fd4d9295eeb3a90c37a3dedba6f2310aee3a59c8760e1af7c94e6892d0020a480499b76ec68a7a56fd53263a1329c95e1bb2fc7e33ed099bd6456fad8fed13602762da8e7ccaaf8f618220911b3ce0ba4f9ba34bd3eb55373d95050f3165d61447f7a5a9319fe0631790a799aa26b720f89bcedbd28ae34677c1ffb99858371a597be74298e296e91431a509bed1d36f404bb5d4dbd2d807bfb90c5c68aecbf9c785550101e98506b5c01dffc9cd56ca07e8af601082584378ed16bc05ce8d9055589e96c75352f29134d870d1b56dc1e90cdb16f993c0c5656937f6a8b88fcc1adaf77a7e2b03856f29126e085cb4f5e415a7e942c019f3f26cbae3caf084e29940835e19b29fd8e9f3ff8faa15acd393d3a48059b4d573088103d9c560d9e8937f1b85873363b1fc68208c86ec982205e91aceda76874a900b5a402a330d72dbc8aa
  | 8=>0xe0d59509237dd081d2be57a411fe88125a1d1ec7625ef2859ce7bf6be61897734363270ed9210bba85bd8960096f5a829e59575b785c73585d776be183f047506519e7d94b4408643a740a623f6f7fd86c94ecc055bf8e02188f7ff164bc63a33a385fb15e8e1671d9105ebbe1972252c830dffc8b0ba0801cf50d127420b75df6372dd12910562de1e5dd3d1a4d5fc9c029db8dc5918dd8643eb0a0a16c5f4a68ade38ebed1c92d4a8f6964d9647dcf3ad9c78e094df2790eaeae6d423d50159c4948966f261baefed9d057a86bf579eadf9eaaef42d541dc1f71d75d7b74076dc027e4ddba7d1645d2101a65225189777f126bd6de671a1e20b1a53f97a540e3a871c2c77dd916cb9bb29c6d0d98cc50077d12c9f0f331c3bb606a767430a64556cc826301608a801b31526b584ad94bdbb5592078ada048050e443615a12fe7f6508f52bc7f55c81edb545896dcbf5a07c5aefb707954ccc9e1a0e69e05ad35f2aa535b348e629b1dae38cd8cbcaf5d36c490631d6c48f503c88602dd1377986baec7edbc50f7e523b6ed1708edd271b6db223cf4b0325a43154fc3983b5a70ee25d4f48cc674ae964a8480c6d885a136124cdfe6e5908155fa7a463952617c98a65f6c145cfdcc0f3cf509557bab9537f69477d80e334e6dff46d30f6b05253ee4ccf2c5a836e9ed30a17fcda76a69782494c3edd3d0760d297362e4c65df2bb8112b9d89d108a31609b948025bae6015d9150f77f48a0a678b76fe5654e1a9dfbbfa40758b0f690a4eb2e968c875bac95ecc07bf514e3cdf9aebcb0fd04d96bfd135cf36425e755fd17d4ea769e9a7a9f8e17629463d5609bcf0e594d7aee59ba9a25facd515db9b2995d226e8a867c37758f937c762d8bab93f538c3b3c9780fa3fcbbffdccbdb6ab5092feb811c160415974e01a99bf10463fb414115bdb3a8f5c6ad992efd7fd78f0fb026adb275ed269634e74396b509f677eca7bc218366679c722a02d3c5c998f63de66d93edc3f0cd6a44a91b050236fbae1b2e12d1c3778d3225ce08ba9c60535c731ffe6b71c9f951b764546be3392df107a0714126e3d628343b95bfba7df6a124dc963a1622023b84aa937e29ebf98b989e8d805eeddd070efd5b54afed1c90d6b32eef558035e243d9aa57b5ee5475cb889849778c8d6d986be4b6f8b67ef13d73818353f4995a79f408c0a64f02d49d452df85275306074e6c60cbaa7b4fbde17581fcbd881efeb2f267afa5141efabbce685bf654c9a61adc171987cf6a9316bc458393d88c15784174ada65fc29e2a9af03dcf5f5ae11b248cbaec986f0bfdd7115ed149a88ab84cd780c0c56d5e048589d9067c3f2bbeb9e68f340c284bf0d8edbd237244cac23bab62622758917f2fc69325257676cfc6e5d61c7218e2f1da02becf24d3bd5e6e37a08b44ae87586
  | 9=>0xfc31fbd93452062dc8e6c29075dabd8b24b2b97dbe2f0e12e1fad7485a6d16268c9e8a38aa58f422d903cb07c3a550c2428286b396eade5a5d2109043f208337ff306cd05656dc0b923077fb34079fdb056c70af5e62efe466752c9964fc40dd029067e9751936a46f512fd04a3b467b2f2020a17f23b6942f9d1b599650f608e1047c51f2387a515c6acfbfe046c1b18f238e378ae1c78b4684a84e44a47980d0db66634df5a603ca0ccb9120102367cdd4c4be907a67b154718ed46aa51db4c5353e7c28db2b407056652a999fc257b42db8d79769f822a373480fc5b20c902a61ec44e30ec7c5a67253a178539fb505dedba1a694f21e4c33e1f544bb4c03655f9236fd278a30634631f319f2c99d1b880675ba69611c650c624748a7130ff323e0897e0205df2c2da9a6eb6cb8fb3ed0d81c9572e53d45bef784b623411df1eb7fa4c5c65310fe91415e02f00b73b02873e6731a19beb53cd759a8206420a36ae8b518d3eb5917404e5585f6557b98a2f03fe972bf43dbb385bf3dcce1a473e8de3d073979546500777eeef08587dd51c50b5b2f8ec128df447e01673c2a7d1bb545f9c50fdb0758d6f04aa077e5509f769b3ad4e254d57156d38fde520c8b06f094d0f5a67cc843a51b1c26f7732764dff95f3019b9d89d271d851644382bdea08f68f723b6c3ae3f88f8e2186e871e997a80a14884d65a5afdeac95234a8d217a2d4fa8e3d4ff92120dd3ec1bf6d0e18f69b08a84ea6b7489f2661674a210fe8fe6dae6d6f9a4fa56e098111e2090c4d785bbde6ef28ca66e4f05c776860c847d9d58c9f80ffb77e7a6ff92bc2cb949cb0d21c72c6c494319da2f688c58526544be907c62c8ce4d505de04406ede2423dd807e30fbdc468bc27ad6eaa8bab059e9d479d15b1b2180a36a6bae0369e61cd8ae47cc19378a4f68ba9774f34806bba21a40b0f6ead89b790c5f16f0269612634e721532a6cf4f0a4cf385146637d0041d0fb98008c2654846ca0d24aaf7d4f6782bf3117ad7fec3e7699b52f0aba2d6bb20db038ba6d95d89f641e4a4d4b613a257f976aaf515444a04a5c069814f4cf76fd7ff8a9224c721bbb314e2667aaeeb6550518488d84497fbd9ffdc37b81f589be1d5e061c18872c17b086251bf95c96b33a5bb6c9ed1833fd5ba6fcf4246ccb9dfd6c7760958fa7ca21cbabb5616bb23a3861d88fb7c27455bdbd9d81a71f2da0a2545c34e245464351da14d5ff3ea27622e21dca65fc551cbcf828359b37e47d98c6e2f122bef0b656e2f8a37d07bd2724cc1202c28cab4db0401f107f218808bf548018f5238f9156dda8c937ccde439fa5a7ab2e83186b485387cf439e513e5dffe87e83c3d4ce571542acca7cdbb6b505c1e3a551d7ce962f99e1160123e00719ce47f78b164be71ca8a263937ae03a979cc4daa9b40c727
  | 10=>0x4c35c807b8ae3f9ebe0493532af687e57db94966710ddf10a24eee61f1785e0946ac3990d074914af31e00c04c8d1a0b5c1ea40bc5a11ecb0e8a828917f25f8a0098be400bf3edbad1ea687af113a79e8c5ac0e56116e58ad7ce107525ecef6c111c56bf55b8c951b1cc089af3be439d4a5341fcd2bfba4707a494f8a5b394c47c5f87989a53e9adce9833aa5d717128365d7ce728bb07bb7017f40fb44167943c0b37e087cc932de22615daebbe2b2a222c5c53386f857459279dbe8a380b82d6f4c86b75aa5ac92a39f2a6fffb73b440ed86a89d6a5f5c584cc94829c8462e3c0a117710b74d2ae6f0c67b4f95fd6c6d7b990fb59b686636fe7d19a83596a2067169390a42e1cb114e3af89643846b369206c8ee31f90c3f40f310f9353a462d17e0e19ee60e8e2818aa9ff7f849976b4484131ee1e10fb4a90bef8b33983408fb682b099d47092d5d932b1e52ecbc2bc964543327cb29bd7a239197faf8949faa047e2149ba451e84d1e0aa84b6c797677d65744266ac5fccb88fef658ace5a790c24d9a023ff55024e347cd544d7066acafef4ffaff121ccf436628536beb006e90b629e4f22cda8ecc7618c7b4621db96d2461ed17d7b8c6510b6ffe1f9510caa6505e17f9cf793edcb6cb6d2a4cfc4d781e640a5aab4a62fe2ba191d2e160146dcf8903c731d808f999f357569bda9fce86dcef4e8a79561496a368c2cb3a87bfd757661603392463d0903ee55f17d0f0c55b5d42db62140fbfd09a0a06e67a67331e1f22e655003ff42b431b95aaffe3475dd62857526b74bda248d5025415d963443edd10af0382e728ffc2c7b00471b05381f3778db7b457a11df8cfb5c9f7ed23d43d18d3d950a8afa7dc2178765ab43d40677e578382082f6c9ff44df7f7f47f912ab3dabbfa0a2c3194439cc38ee9cde1b7d71b24a53a422500d24de4c8d1698c75e57d1af5aa692588bdff80cca829129755cfe0795bb76abe210bb07f332778576237634e5613d0ecabb1a850f645b680b8072b2f8ea51a929335cd69ff4fa79eaabb4b25dab52604aaf43af8ee0de300cf549fad8c16952ffb14cbba046acc60c6cf9871436f3455428bca079edb64291717ec63de94a82c0adcebd86318332dad6bcc338632c38cc6660e89340609e9f41b596704d3d3ccbc7e8fec9773ca7d1c7a2da7cc80821f41d57cfb69567cc60c6c41f96756f4dcbbd0c50caf7d3bd163b5099a4a0c463d79a1a9d81eceb85364c02718eb7bd9b0d17b7b816714cf6336858f4ab1f989fa4e1e2e5706811939b1f169b6104927f2bbe90568be8d96c9afdddb78006bed7b74cd22123ef4773f6d5129004e8e861a6ea00e91c50d69bea644c612608238e957f0a6f4f1ba7ab930af22e0fcfe040d5f6367ad7ea29d68880b58c5d881fdd8e7bbd123c771b735dd9e518275d3885da
  | 11=>0x55f53e39645468c0e2e9e77e9e26cb41c43e0c2bb49ff2a38c3d0db36b722a61758c1bdd0625fa1916f1122361975116826c9d1f2d213340de6f3eb0ec453b7cf199040eb060844add1ccb6420990c85cba707996b653ccf1632f1d574e39abfd746f58308ced2b6750bda844193229d84212d9e3251a0da907044dffc084ecd432d343f39ea471d3021aa288b836b53dfff50e25657eda3e4fa72e97eea43f2da11dbc223cf3f2fae5b47eb50cd0a17a8599e67c706359503e16ddf55e652d0487749ce78fc8ca420494f0614124bf3de548dd5a2ef2e32e0d4bd2b9e547e3e6562a1630cff5f4bb0b8ce383182f07bdd1152834f27e568a752229c74f046d80bcc8e9231fdb2c34fa1aeaa4bfc40340ef0821f101f943832e4f7ef29d4e5a130580364eb3b36e10bdb28bd618caf0e03cb308a2b7bdf068cfb7305511fc356fa548157e7d9aa5c07736c8c55a4a282c1bbaf5b9df2f8e1a70cc7088131080e1644356fcb9879ebc988e9e3153af2add8e56ad0cd7a2f4d78ab0fd921d0bed3b7d2ab09cb54b6bec72366070cb5d70daeb9cabba84cf67c20cfd8bbf7a6d39df1a04b3fb1dabc185a97befb93514b4338e13e38482c5985c9ce71eaeb839b948ca4274a5842df77224921f1e162c8c1dc2343fca88ff0a825368fe2f1144175a1dbb912dc610de86c26ed958dcd4f524d3427b6ef8d8fd05c756187f0b146b197aefe9401c4717755d466809b840e43dc3baa7b783d20d8e09eeca8759860bfe0435bc7203d4931b0037229dfa0eac5b52a32d6e814a30541256a890fbbdddc61fd2644482d53dc897d218e564b528f2a717fdfa6411b8b78d87b6969a70d9e1f63480f22b393589bf726eb33d4c0196022344e2fe82fd8b8f43e0b78e6564ff89cd56f1f19db0c85617853edeb8bc3d2cc64f3c55c24015e57725acce46a99a5cb222038346623d623d4a5b8d988252f510bc9fb4ed9fb18674381792e6aec03bcfed6a8ddf762e0da9f71f942f38a63894aae2e4cd2491aba3437c73ae74966f5c52727188f22ac2fb855a0ddb63a5f98e7761f2a564e3b0116bbd52c7bc2d2237d28bb9c1924886995d0d9b33b72ec944756f3823a1fbbf7eda9518d2c88a5d8db026b835961e0dd1facce538b79512531f98788c95aad1cb157c3858ad3d5a4b3b5220dcbf4f7240b6de5748324b408386dc3e906390a7429f17809d4de38607be723cd0aa0ae4b4cabb2cf12f0b9891d64cca4fe708391b753a87c69ac95dad391c8bb57f8cc9c4ac5b2e25ab524187e0747881c0f4bbea2aff7e9ad684a06f1f74d7653982538e55ec9f860046fd2ee606deb4c0765fc6e83db193c80f368f9b53fae726eb46b10fc7dd49987145e86d73b293fc0193cd002a2371d57b912d60fc2ffb0f63146a48a5bb3d521112044739e968ec727c8d0b3a675c1
  | 12=>0xed1c485b776b0f43ceeb7d6209ad0911d712b23443c7f077bc821db55bdfd5e6325c28acd573f9687e6464a5542b42d052531d870ebfdd987855c2624bba21b49ac3c2428e2be6939ce95876dcb13e4cd1a4099caeda9915134a44b46fa2b25f3849b9ed996331460cfa8eb9aba2cd52590f6757c5a87636a8a9df9c3f8efb5f52ebd882e15ff0d849a87fce9909f52ada6c608e998f2b56a1fbcceb03f4274777e956cafbe5657b4d121b6944079f95597fbcc79302da6f5547d9878d510dc3d549349d097724c8d0ba1cee2d8d82edfba9222652912f70207bd23ce7d86f37dd36887392f045a84be0c773da6b686a3663d794eddf6dd9e11dfe7909cbdc5d4b68b76df2b981b50fc1665f53cf89e4f18546ffb2c9bf022875fe0353fed6ef0e3459936ae0ad5b09a3d2082d3a491d7b970ba629a11790f118229f454b718ec234390c9c624afd5e4355dd5f79b8fddca55a1694068de5cc3758aeb87752f7c57c3d5a4c9dabcc24328d59d566570b4310bcf2fb9a2c8c10e40ca22bed58a51952fffa43c18842ed6a9e9b5b6d25d7f2a6dad828bf39620f6b6e4f8a874966940ec6986a89cae77f65390347880e7dec59e16c231e5987909bbeb9ad76922701d74970829b626e820e29f42d18f3583d602abef893fd1cc5daa6f7da0eabc16e1b47b2ebea0995d2e4aa9b1d18042cac399709d7ed054f55afcd6f8b94cf5ac6239a829c9172c22770ff6e139dd17f02d04672078b0d4e43187b564fa8f6ba9371bd9813a808a7bdd4345c1a19dec5fc48e42e805cf75c42dd9d44d5b07ccb6b6425070333d2a92846dbb6fd0f4536a286a2240aef10a10dc240809ebb8e1de5db142fefbcf3aee867a45d38e938dfddd2e8ce808138fe489a179d5c17da0996c0f08f0270c1859ee0e7c32410bdf63bda471fea643618ea84e424d40f8045f8275629d90356345dbb53d990a659a99a0dbee0390cbf2eb080d925370bfc997e69a2b2a81acb2947b4f061a9c094aa178b6095fe181ea3fc60b9afd3aa49f0ac22f0ff1e3a3f8aa7da1be4a936b053af984de0bb190d2ce2518eb8537872afaeccdc309a1b6d2cfe1499b5d0c08dfa4e8b86cfaa23eaa79ae4e7c3e0a9235afa41168535f68b5b146d4e1219b1b280c2aeba87d99bc6b2fce26d8518e7bcbfdb0dc9f07c3bc25c25820eb53b923cc92003bce6da6fc8d2bb3413ffca9e376ee14914dcc93d8602afe8421273c3f6968a6dd4c1441f498e578fde8a8987e28a8ed38c0d28d97d6f9f2ef9c9b7c3f3f8afe0a6dcd50e7542c361133547d4f8705253d9964739e4d049d63665c7e3dd597563a0e2e9618a5270f3b24d7015ae045e69245270d35117caeaa31c95abd6c7e3986236271c8d38d33a331fc77ee5bee2b77f76b5c09e6a05bb3d62f4a7e8566bb8e16064aab38aee64babd6fc42a2e
  | 13=>0xa2032ec15212338a526fa47a7131f917296bd324cac021a6d8d924492c81dcff834e7e60245cc31a87e8463b8ca07de0c411b472e83bec7f00270d9950cef9a32aa6d81c6efe065b40d62ea500b5225e58313c0a8e2e71a42490a8be5676fe75371ac8f36585e1225d80b042ba5daae04c0d07bc58e6fb8c699df487a83d8d219135d8260ff9368514381ee1383b38ec0dc6566b954f24d81cf83e34f220f061dfc116821cc043e1f5d68d2078024cc98f8d827d03f3038fd53c8255369c2d97c6c387b5561c7495d827a66cb7a5dffdec5a430425fb39dddc94038ad63ecff7fc9656a5ac6b73193e4ac6730aeda937b744495ca723afac9a6cebbd392a6655827e02f97e9b095279983e58189e2e23f41a15219d8903d9675143bb130a54ec798ed340219ac161371c5983a424ec7cd6b4a2658bc63fe6fdb4624bf3a5b538abc183919054305277e4a4407dd04413c795860da9194fa635aef94ad98db22b6495423a7b8a45c7ba84baadd959eadd8ce99488e485f229a6e8e8c4727b5dcd4d9c92c51af3d38b7b61cfc4c7709449202626cf6ab0d14c93451b896434f09d4bcabb343b09900fb77199dc7faddaf200ae72a88115ce8b099837d15ee0f03afce235fca5ea6c719fa847f82752e85dfb5aa42d0b8abd3abea59ba73327091207620bd1c5c1909691827508b5e87ab0773580507fcf56bf6024089f1f82ee016b65ac804254eb0d26fc75e389e21dd7dbbdb2a99c8b21af276cfd3416eba3c504840587eaa18e34cc6d4570cca152714ae69abd2e6992fddc64966e944895e4762e77178e5314274602f86a54efb93672113aa9027ef2a13f2c6461ed9b92643ec2788d456ea37036621270630b7d5d5e291b21ddec9245b7626b9972c21c7719b04455f88c4f298ab9c86056a4364eb6d0340639f2a96609b1b44649175c24c8e1b35fd112c1a761dcefbf27b15e23ac3fcb3c2f3b546e137ce166c8ddcc4b037f2e7fa819971b76ee77df88ace3ec0d4333e05489681062bd50914801fd8dcb199029211f936134b007f51219a5bf3c1af036df41a02d46081ebfe205a02e2dcb0348ceff70e82583eb5fef5c4bc02926e731c4db994f4e9ed2abd66c9e70cfc59ff378cf2397d514598f23bfa7b650ba9d87520a85cb8a972382e9ec022cf912ad4dd065e23f9f959bfcc7dd64b5ce14c37b694d0b5e2160fa3d678dfcf9fffc1c46414df36940f4c406df69a113cb95d5758e330556eeb34dcf394a03664ac3bc24d730b5878ebf168842e7357ff58992e1cd2b35af6860f0ecb0ac5c842659497cc0d3c89266aced5331e029494fbe193be24c6e4622eb790bc17ff94a600d1a2079c0754bef507773ef1c1c398aeb89f6fb789a5df4f62e54cf502c5b17bac9a11b421d6763b458919474c6f1a66da02100880d7a860a2212d9745fd0
  | 14=>0x3b6c716f7f4d173848413bde3412f8f1737c2989f415ff6c0ec390a3e2bf6e7d06696fd77db775b3aaa5c94a708cb4dfb51271296f512884022642a55f4903aa8b6d6c2eeef825f596f331105e12aed5c26b8e5aef5c690278a593837687fe656c5ef8243e19d80b4138a1d151880d7b965fe5f2b574c7a60b61b16216c94b9e20396e55e99d1d3cb29e50907a93e0f23da055b09ff28bf69bed784e1382bf38e76c69eb50224c180633ac7c32af35dc0945aea8cb9331ae1286228151628cedb01b9b47a793cd9847f1f1557537109567ca3f1f90e747ba926ea9162e634334b2195c8dadc263917c94e695d864a8be18970c1c7c1f6282e0f89d24704884976e2896c5e39719d397ab51ba93afb4515b79424a3f376fde61fce75bbe3fea024dc01fc1d917e3211acd1d55a9a90341e42bbb331e7807d9286bbd49dd2da2e93315d7d3689dab121a25ecc103445e11e33a8ba58829f3c6e09a414778ef062282a5e1b73b052cff4f1feba9c26068ebff794b11b6535f3912565003bace0de41ea41df169c965a4432c421c8a230b9741cdcf9118b58f5e1a0f602cef516420622e784637f83fe116bbd821c4b55ce58f610a955bb309256c54b7af185635a6f062c8d880c75ebbf52047db4b4e9e0e386aa29f592691d6dd5ba09c5f4ece59837f7c2562a2856baa0ee399b001f8e8ca786eb5537812d34e43df07c63b8cd9c9c53f2b0a61df052f7278e211912ee52e4ad71aba2fcaaada9041a4c81986a5ed5557d5ae95b5e0cd5d6702b772a840a6d86d224e29475d39684191623be889bf29a380692e589b5b7d6eb8811ec967ff9f4ae88607fa7898ed54df01b0a5184378e85ab2338815064569a38cd12978520bbf88116b7cbf816f7c3b93029b8ff2093382f458ec355f5de8b8c36ca69aaa82a407518535ef867a85b1ae9eb7b79dcc48de5d84442862222075dabe77112b512b8ae1ceff44f94e4013f6e4b355914b1ed9b5fc4e38930a44790785f3f09d69fc6d035216f8af951362a78fbf91c31e0d2663625771c06cdc2b1f3e6823c7b72053e0fd73d3f214bbf0f9ede38148af274d87764f8347ef72917dbf829c8f2c461bd752bee4a101b2e9afd667815373270ee8b903bd9ffc399211df893e0e7513fadce9de9f459644e751cb65d753ddf2090b39fc13939cee54bb89fa62a3d047fda137e5b8d998e10475fe5438d8f26f791516f6176480de1c19cd2d5786884fd90a4d370dc56bdf57fb64485d0567033ed019b417754fb87a8d7f514768ca64e436b5d4e3fa3fba249289d40c89d2d0ab40e4ef6b28abbffdd1ed8f96f73e286c1d879f111504ef2847aeaa463030c891fcc6dbdf8f5b4885ddf542b9e6cc8122e3ed7b98fac647f7deeb4ae9c9bfbdaa7df342e9126720da57fd7a57b6261eb1b632e91e0efc525e937accbf
  | 15=>0xab9a187af35aa006d3e4f7c4b58e94449298e51a150db9cf68c9e33ab4d2dd24db656fad55089b1ecc3d93ef9beda432014877bd971d9f4f0fbeb40fa294d0483cc9ac3958651e01e1c7f0fafa461f2353a4e050b1dcba9b7021c578d8a9c2d33323407a0a9a011e66702adec0c94b219db1032b237a493d583c9358f727003c9a7e106fbd1306d1e99f8157eede5749d4b48184adc557edae8b146645f79cf8650f1af3b60837f4111fc5b7fb2a5268364b8a0974ec2754f2d3c20d34bb7222fc7b282e3dc65fc5b1568834d4b7206e792d807b9204cbc382b5c3fbede0d342002d8e29d0ae457c2fe2d5f1edf846548a571680fea34010b88bdfc475f1cadaa7852623715075c845da6a694267f8b53c82f101ffdd2db5b8b9efe28d00c5791131dd08707c97ff2012913bf4dd84af9b5ebce3005fdfb472886e05549de5e8d8bf87cdb5739e1569120f0ed76ca3bc28a496b4b02a1fe53da64269ba37187c2b6e61fe64cdd8e840fb7232688546bc9c2047a6aff48b07837537f167f098727321de650f0c11a022fff53ae13e24a422e3cf123a8f0e314e7b97a9f0a92d31f16e8c9212fb2870a30250ce5da24fcd750352db2f52e77025cb219cfc8bc7a4c869ae42fa6083bfc8b4d7c0260e351490bd67ae73ffca9f562d336bc2acf16e98399d9a8090e4b9b3df55dad8d3e8017b70b70d376eda70256e2e7dd86579c6165dc087c1a57afc1a53f19b141dfde416a710f128fdae62ffe490be80a0aadc1cc2ce091933f2e6926392b2131ee6d990510d0ef5ec7e0bd100b39ce065a8f1041d55a7995d350a34a090c8332d129a5bcdad98c83a8d20da4306bc8bc8088d1175603ba6f1a75785681629a5a40f6f87414c25fffe20003bf80162d45d12feaf4d46f021e1a19274e104a4218e86b85f5cb8dbcec87aaf90b643be38c292dbde64c3390f0cbf95365334fd5b8f6de7c91f15803bc1a6e1033f17c7ab50bcdab57632dd5096ffadd878bb270be9651e8ab75d2223c67a94bafa9bb8b57d3812fa577c8aba5fa533748566640fbd11c97a252d44ab4c85ece7ca04077e2d7f4348b8459c7b318f6fdc00f7459253ab7c5f3351ce569def05d3d5b25bc445f33139e9f3070eef536281622905c1b2af032bacb597e6f780c7818efe5c5d94d732d4e51db2de3e19d7a2a9878da3c7abd544d0606e923bc886f68b90952bbf5ce71d5602e2ef2acfd5ec9bebcef8da07764972cfc86e90b48e589d241423462c49f029dd4ebaff696d99d08f27425d01394f122547cdeccdede68932c46762ee04c0ea4a3e0d5413dd76438b2ceb1852d2274fe99750fe85be4627cfd2d428c2690911db1e1eec257cde1fbeb8d2e70078569bd662496f57e4ba505508a6c7af23e16c33eb147d31bd7daed3dad9b30bfc27733535fdb1bbaf2965f6d0a60afe25
  | 16=>0x3b8f030ea8e7ab07ba8c77c2ec49bf471bd3292b817d53ced64fe2334f7de7222779f7ef993efe966576a50486d3c8fe5581cd5deb1c1cd7fc69d8724f1654a31ef4d1c4b238c49dde463e213892ed988e9fb56cb842684e2d60c7b7488a0c0957f89d6b1bcaa44f212370280254693af066d91ff459d8f544e4ac70c4d72b118df566d8612346697876432af4352995f810cff8a610de02915cfc54ce1372832c4a89869e7892ecddfd4f0e1ae5d9be84e7bdfdc4117e2f158d1598251faba1fe90cbb683c83f01ec9ec4dbb0032b2396f6a84e3b26a030e788358a8ca30ab7ba1ba9fb78e90eb7bf2a0ee42a2d8e298fc0b9e4522193ac0a61dd253ee8992d7af3e491c3313f752166b586c92775bbf475d1db2afce1e9c5a53935dfea1a3399589f9928febd4f3822273f4e6a9a750fc9710c43e22c23b42fac44fa3af14f30a0a8a9538c52c620717a19f2af66a6591c955ea746204e30e1cbf98e42b3f3a09a77e191d3375f42aa2b9c7a441f9ab1a60215c204ba7fd243ecf01982982757de4e632a7ccb62987ac8e77f69e1223aeab28e40844fd93930ee48d410383d745b602b97e39bc222c4704234ca2e116adf04261bafa2ec45eacfb33eeba378a23b161bbd910bb870ba464cb9c55b66dde68641f78cd6d301178b4d1694c24e5b15a94b2640740ab35c03d5cdc62cb28f6525387c72f67761ad02ee2ea7db614ad336aacde884ea448f4a8835c056d0e61855921999e694118496be65e7922ea439e3f200d4806b8c85f8d1635d42668dd99e8a8859db1c0e2bc6baae4c0834806a4d36d4598cb6093c29cc6ed71608b57315419aa715e31529b1ad771327410a9399b735872b670c53b39f89f0fbd2daa837edc192527b231905c05e62c5ad3fd238c385c30847bd4a0624a598da652da9893b644644454bab2fdf221ad8b03d2c9c09727a494285b0d140b74d840b3fcd5070927dfb0d504f5c9a3d8e025021a570b2e0b6ae894ff3c0db1d11019590efd61cb5806a1b65386a389e423e94eb92ee25564182b8ecf4588194f7936add7a66568866752668baa72fedfe5865d754c4830c9698a673b9c6f8e983b4c245ba5984346527a7c0ade8beefd300e36787f7b730ba57a85b5ec6ce4845ad7c320e7a361bd00b875c7413a29d5d1f69d7e36bd88b064078a7fb1d2fd0f7686a4a5fd005fe4b3bc7ada3536058868cd33f622a1e91495c26ec4c193e739f6e33f102e3a7d5dd85868e6245e0c56609d016e808999c1be5b8c7565fa9b8e07422777dbc7389d6a0a2cb3354df297ccb53678863814ef296ea58b1083ad0677762f76e99c6191327b4f4038bcd6197b7490e43b7f803b81a93b65bd900a31a17500520f25570571a085350e89ad55300056b0e1cea6f53c310bf71a29b10e16b512dcc0c385166954a6f65687c3cb53de6
  | 17=>0x5a5a60b8c1237361104d319ab10bf6233847fed9c4fe785bd4b792e1afb5d36102ee2fa4e93001c8fe3267ece4ca9898e21d3663318eef88b97821bf8198db9ec7402b22d09f51c304d78783e54ba6c7caa42e9221b3413fa57cdd4e25d3bb43f3e6e4e0e3f5a060e2062da66b08a8ab0ad11bf83b833784846d970c1527c48b173a8b507854ac7579dead4b55ed3ed41d995f179f76fb7f488b4997a80be52f5690600b7e7845d98ca38d0f3b09d438286190fbbc67ff29ea05f4c1ff661a78c6f525f5564d03ea1f1aeedb3febc2e3a43426ebcb94954556774309dd23bad284f504707d4ae924d86ae3e36aa0330ae7195f95049f778e190daefa520658bb7d9e3a938677a495829d0c2e3fbfde0e8bac7407aee42596bb396021e892c76e02062be5b4af9c9f414569e39a876ec7295a6365885317128e079100d0e6f781035db15095727e9ae6182cd8831f9712dee1cb94fd0500f132aeff6945935116d4bdd038bc4db855a369aa856fc8b7c12ef752c8a054fd0170556a61f45f0f14e75bde16725c7c8bd25e1dc7a5b48e7e8ce9a95b09d5a783de6676226e0d34957fd76809fb63f42483b0d639d1c2148a757d6c2c645cb0dce09083e28c121a1e0f9bec562414da672e6c05cd55e318d0b90a3504d6ba48e32c92b9887c96e0af75b32d616f16b2e36ea915457755ec9c2fdfb10d4567eba4cd8730a8bee3e9fbdc7fb7ee73ec41a3485962d5651b5b1ebd111cf7818e7081e991eaf1ab34db7ec2ecb5fd000d88a9549036e63d90719009aa13ed8d220c3994b8f2e3af1abb06181b352d6dd2ea74d573257c4bb07ec04d569baf0e681a9f041b3cbc6c77a559de19b4362bdd699e02f3932b7172069466a56c3a85c05a5436a3b9adb55b825135154897ddeae16d22bda8f3913e29b5253e57c55a94cc1a9d1d2afc5016b4b362738bb51c95de59dd513b267d9eaf2d6acdc1ac2099c9ca54bdf5d1fbf1e55800d0cf8a37d5d78422c1289a54cb06ea87506a072d1945219752b97c091a44db6dc16ba4f9266482703f9d9416bdf9ba163836520b1af5395019a5f0840efd5fda2d6517a05ba1f01aa5482f72709600db05580741257a52fdb335a8c46da03d8d47636d968261ce654d495bea5dbf9cf6725045c5819b08b949b062993c5ad25622e533ea215612ecf0f5050157a01df3f00459363287683e3e65ba5c2a8cc7825e1e821a40dd712a08711f9f782d0d5182342ed423fcc5693a2870df49bb1b367f4c8b411b68c417445480f21bc2ed00bb71453889f96105985fc4bee65c70b7883cce73d4710343d349ee6122409b735a151d7866f3956b80fa6bf0ef60c311975083dcd538f1e0d434663ac9aa11e8f1385d21fcc2caa096dbf31198e82fd05e9ac3ba33cbf13e44950aff190fc532b75a912bdec4239186cc2f70520540
  | 18=>0x172ec76f9d63e61981e816379f91606ec3e363680be53c19ca8731bdfec427e4049cfb14bf6a7c432feb9d46d9e1434e8b165a4d9702459d070df1e26686852ca30b8ec566efad901b3b81f9984ba48a9539a32c5834030f7975f230cbec4a4308df13ced91cd6304e0cb2f59d388e7f6ef2994c9d9561bea28df9fcf82c83146fe517e224e6070f0bbe1b53da127b2b4b019e5b3dce96ff1e46c3fc0e2567577a1d1a246aa5e0d1ba98ee3fd7c52a5c376900a6b3706d473f57edaabb17f2b9c9da50f2e07e3ce163bdf3c92f5cb5994171c0d300297061dcfda993011c3b59021041b8a51fb259cddd7fa801a995fe9d488050103d5939210c632d4b088b566fd8ecb40c8fe0ef0f47d7bf7a7e81491acf50c64af092f47c3da321ad2b1c0bb65311591e4e94d11fbfe03cd85e94a86a4337be52017e3456b9e43d0a20e32a2c22a2f9a9df817b4a6046796b991f0b49af668e30131df55e407c6fb0668e8e7dab888d4d93a3cf712d625d3338b8c98f681f6018ad484491662a3de8f610a51869b29eec1c214afb14beac4944cd8f96be6a9bd6035d2d4ebea592a2343ea65e61ae7ea0c1f3eac8ca159a1c54d83cf3e624caac1b3415ac893d79867648177a8068155b7d906075ac3867c15a03aa60b6cced58adadc93cbd934584e5ff90357dfccd8f196c6767a542951d26b3a61e508206f0cea35f8677f2a188c78a5810467e34e32fba1ad0568591498ca63b908fe056e8ca5d756f073e7c3f042ed0ca991f8bb7089511eef66e3785e0d8967cfca931fd36e438a309227172aa0849e17b4dbe98d5d14ca4de9bee02203f3034014ca949f87659dfa247160305a8c50c7f677f3acf593f63cb7955317b1f1a09ee1fc9da94d7ccd51917a61de1a0729554ed9d88d6ff333e2df0062448e7aa7a4779bcc691b436fe252b330d39495b01159d4a11e35c329fd0a3a7d7ddb42833e8488e804868cc82c7dab3a6a91b6e953faeca18f96b2441e161b457cb7ab22e53a2279d17b1e7729acedf74737892cd852874f5efd2bbc161a4656cb3fe4f72312fe6a098a05fa64f5e1f83e602fe08cbe14835c4d67d2cd6ff66abbef43846bd52e97aa6b31e02b7757e0dad95ce09cd3583d746fcea52edd94b6fb582600423166a0a9b7dbef2f6d2fe6e0405260079602cc863c2851bd691e5164af7247d7fbf64b0d2d8d01816d25836136206bc9cf406e712c11e891faaddc751c83fad7c4d00b728db5acad851f32a415bf95d60246a6a642306cbd3d423236c0c42f45b3db109653cab82e774a1efb68aa5a238a881d24383abae53ee7842088b5b094d1fe5cb5045f72f8496544dda74cdf0ea992a4ce02a1da517ec2394a61141d2626fa26a13220222a66446501173af32f68f54888ec410aac4b6a3732294164b10f475d73b36ded9b4d34ac327e82b
  | 19=>0x89886aff44d7e7ec9b7acabb2f42a29c26e44e9687788623fa1a244089a55231c30154879461dba3a88c2420fff001c427b115fe3b24781e3d4c745ee5d082bc38a510b8ec048a099dd40ad4449c667735e80c71549924e16a70c73ec4394f567e2106f00565ed773d625d8b65635848ba6de63eb68cb1d593045a43f49f195c2dfffadf39f34c5dcd0893b1a74e07cf07ef5765179f92416893eb2ee68eaebb28aeed09aba77fcb34ba37d85aa6a2c80ca2ccc2616d37e6a2d33ef21c84df7c7a7c4deedcbec0b017183b703476e2b2fc76b36c34b3234134861991e9453272854b7850003d7fe83c5ba1f4d86d81140566a00272e051920472a3fd2b2f67d1625213c221c0d5dfe89d76e2ec791dd1fb6f5ef89895d7ad847de89071d3f16c98fb5eacc6df298d3bef651aca8929c08fbcf7e73319352f15b458100ece4856e5e5d155c2d7a0f2dd69cfc7fa2bb92376082279e8e3f5e41f877ba1ef37bd3125aece2f0ccabc75afe6c4fdbe1f91a2913cacb9ebaa6a04c48e0a19c75a1535fd223b3c697fa0809d87a39f2fe7969f12baf31eadc00827febe859650f68b525590bf6d77b9eaceeb9eb68039c6ee7e3104093446401c95da0643b6d387f21987ec19b70bb173a776e6e37a972d3321c08211663975407ad25176400398b415e367618d79a9a4a7fcedd2c661579ebe2d84166ebfb8703c778d9498b92e2343fdb50577e187a6d0fd95c0165811a1be1014a6fea3d0280a5bb2c1c1611555ba623b1f7087f9fef7d6069567539854e58a044cc368697e6f01a98145fd81a081e8661a5ffe69af6f5d2332b54f031774a1102b6e0057eeb351d6ee2a16dd7366e4aa0d5d885d7181a09ba78829c12054eeff586efd733d8b4295122ab7b44e497e400206cf024f213089e2c34b95f33feba6a573f3b41deb9a18caae3f169cc002f9df2e34e49b26c0f392e17cfc5a2c57b99089258ac0a07471c60a30ccab454cbd405f40e75146fda949f8e747ae81f52d25318ebbcad8e768833392c1291fb4b1c753b49c6e0c178a1001fc7c778d912655af117887361feed1d5e992c260ce9a7b05c6290e9d90379c1c53fa260d9148a2d543fff4ab894f8a964cb26ab4aaa226d70dbdc34aca28ce1f67ce8698a6e8539d25d04f11483aa6b5a69fcc8f873fb68c0922938aec84b47d3e23c0f9e2743f1ce4e826e86f3559348e20b24c743014d1811fb7867df21ca85b4a1e5c25b32a2b24bfbf66859b7b4e3e17c24d62a85b348b4499c394eba97926fafdbacf7bd99b9bc92dd4775b54e1e3ca955bb43c2c846f26242f48b81135e1058673e24bd561ca87d24759c0a84b92c7b5f9fe4703da13eba1535e93aba8363c46e39f35e8d0626b95259dafb3f24218b53bb02e930227acffb8719fd243a18f62682752f89f92ab79782e4c1f3818c91a4b
  | 20=>0xbe150e98072d1220f6b35a28558ec8182dff38856a9bb6bbfad691c2d5e41d3892bf5543faaca58491972450c7ce57247bebee09226862667674bd0fcb9cda6fed3c5409931ec3fc74945d371d383fc45bc57dc2ce036928c924ad1abc9e49c20050aa925757051f4e2655e65b1f7c9fe09470c1e361b52b57bd012c0a8accbf3d9d5c164ba489a5648f1745e434bcd94fcff777548c4d0ed90200b66fcf32066a8bd2b7acd42292c1c7f8b67318fa7460f0a7184acac018bc62c14eda7614016abe2dbd1faedb710f2d52fd63bd63a223a27c49acd5764e2991e1630b746aa84ea6d39cc9c717cde79ce61cd8a938f905dea061fc51a723f0f1932206ec2337c83e9a1fdf4c84ce4a322ae9761c748cfef00cda60fc4ce42d58298084da75a3adcdf66f835b8505c962fe34f1a5b922a8a626fcebeb01f13bb2e0d9ee8d490bff876b6e34515978232a1196af196ac2b90a0a81df4ea0be7682f988b3e60b0dcdd9b0a497334f43acab4dabbf5fc76a6d4ddf6a3067f67be245e88b1c8bb4938f5ae2494a70af55a84445b04cb19c1d78d59b4ec4bdfbb227d8dda4c314dabd9faa6a328ad07888028d1c176bb8eb1d5cb5704a9b41184fa7851d8bb23dc5326fe71a40e0f44b2cfcdd125f16eae6f5b7965a148c0211f0758d80b2c28217ae0b6f6e84243e4748ed1822f9ac56eaa07071fca1e4a0d78afcc84b4b5306d856cf2331c8f3451a8c46acd560258059db44f8aa10a847a7b222a03494fb46be89cf09b17c6d6a77ed0460806c7afb1e306ccc043905c96c0088b1dba9eb3ff52b49f4e529f93a9633d8f8b1fb317e2b8a8cd1baf6de493aac04c3507765b3882fd792c8a1eebb85fb1360f688515fb4bcde4577e624897c014bb96d5de90e33b8d44deba0e2e8b4ee2b496983d33bb1ace88e8cc50e8cf2771f104cecb11a0dc5ffe3d49c51b88a0c62e1c8d14ec691d9a6ed9d5ccacb374220144da6e560b2ef52837c84f75aad24a8fb32d8579e033a1d0ec9d5283849d67452dc58a4e24bb03996730da524180f3a5ab371c9fea69b3017f5b1cf7a0c63691c66b9c1981a2c8288525b3ef0cede45ce52fe430110939285f72b09a46cace3104d3f304ddea17e33255fce62f7e663571fac7d32abd488a4c58d0e4645ab1b802570fefa0b37de40ae3f2ccfc1677830bd3e111ee2f0826e30b824cd216b7a44190b672286bc75948340e897a83475960302cde4c6fed5d1dc2a237af7786d84cdb0b0d532a8be17355b8580b8b63a46af8c5f20c7888d1a8ec19b02084dee87aa28dbeea0c4b5bf15add4b2a2588299d8299e77b30dd8c9c199a3064b97f17e67bfc2537955ebba8b5f109c27d4397cf4ac3bd776bca25772076e1b399801812b9379482eb0ad6e465adbb04ec551e02fbf0e3e54b115ee79013a4e90f0268c1e71a303002d
  | 21=>0xdad72b285a0734169c8357e0fe1a565703f87c899c874e102da79e3fa6792bfb126f7862e97735524d132d07dd9757fc30605bb8ef4eae92daa25aee2c74d19ea6a744c820e357abd43d9eff883fc2699f1a7702b558797ecada64f850f3445b9433b4446695423a2ab9653c1f0bb0a7f8d6d38e57bc1159dbbd9ac3026611dc8cf02ef58d1eb4c0777718c5d33a2d557eab5a82488cc88d6d36b86972dfd564ffe6dac180984435b95fccd9fa5975b65e7dc0637ccac232108d6e836ea404f966dba348aff3ada44148692031c0545e5fb92d3cc8a23277ca2ab6999ec1a7e2948da4d6ae2556f83a41224430fdebe7540dc2ae6ee40a0b79489fb1e84d498fbf533a8ea2b1af425b9a58054df6a6379a67c2e511ecc5fd7cc77b547ac878b5e9afc622801271a0de8b67bbb24fe6bcfc68bf2dc6bc46f292be792561de6d265e2b2883398e224c9588f6afcded96a2699fcb15049f0f11887c5d1f52faf56ba826cd364e4755722658012be8c0fa5d84667c8a96d52f556d7667d887ca563fd4e0627a74df173444851a065c76a211d4988d3189d411e41f54f07c6c579a984b839fdd08e35ba8705c8198688df037f9eac986eda573df8e1ceca31aedf51fc7aec3523d247d2e6cdf99666608cfe2c8da0c258257c85e3978ed50ba39f4b0251e516db2ff504f0a95bb677cf54ccd26d9ca8158289b167f205f2a6e981c9377301213ed7ea6fd7dc065f81d2b61534cb6b4de9d3c3aa596fc4a9261f371db494e06dddecf6c4be6458da50ebf0cd8b44ed36d5ddec30be6f61c9993356551cf73734e340e5b46de15e6393f6e5e33f5c7988a1f997b2edf9a2514dedb6223e76f2534af79645127413c587571c963d7e3a941486b6861db62c9b97ae9c2a607a8b57f39a0b6d897816a33e577050d2cc5b5b8d2c003b7a263fab7fc7dbdc678d33b1f5f24b7172b2267f7529fa560b85c2473f6815e499b640fe565eef79931aa012572fd84968b98805273d552bfb3b53178fcf684c898dbc4452bd6d04f3a8f3d697eb024fbb56075d85272ffdfba45d536e758906cb7f09ff2d7bd076d21c485c650404dbb746fd37c67853f095e6c4e00c7307ef2d4beeee5e6bdc68f87783688d6eba3f1a9605d450c658db1d015e655f334e6a035073023ddf6fb080a8417e95e4d24c2e9da0981e5d25ae21fd00af5a0cd46092717948a6ee86316bafdf0ea90b7c15428967dc29c81e0addf5528808a1945197640685533be66c6fa709b55025f8e861f3e1a9a2ad1a29665e1b4bb1b75078cb512f8a525bd53123a5250d94d3bdc2599368f0eb1e28ed7e0b14c797530b774e5b7706229e0e298bd21737acaaa52b4a0a20720c9e79b4251c96f7eaf2c23aff68268589108d138829c187e2b695ac469275a48e19eea31db018a94598cfbeb659516fa219ddfbd
  | 22=>0x2a46164b118932326a40dde770ad62746dda7b21c8b6bda4173ce8a5102f9e2268f09cf6829ffe55764f1b2ae469c4172a79fad87d4580093da156a3ae62848c63041a827bcf7d886fe77b11a5c70877675a9908277e9d5b1d9e35374528b58b16223f82a8c7c63a6a615160273bbbe41a8c444cca214beaff22d2a96d531fe18fc43ed6f39376600b1ba4e4e4b78309358f349a2c09b7975afc0f46aba010e08242b7617f7bd3ad8df55d98dee0d4c85aa805f4af330a40591310af89fd28b32bb3bc4eb27e2f96d2f68c2437df117e1088540e2fbeae24b8b14f53ceb0ee05d83a10359f45c0422c9ab1ba692f69f0e352f3ccd151ccc981b414e9529c316d8bd68a900152757be8d129f1aa3f658305c63cef4bd888d88d556fbfd8a624418aae8350a6e72672f9e1d9752569b1387a4732b8f39c5a5997e29229939e1e9f0dec12db199687193bc522116f1cc3d51ef06ce541df612228f3f0cf9cd96bc1b441558791b3fa1ae61912987670670c17962462ed3350790c3926687dfbf7db5c0818728ab7369ce556def8b1c545efb18f4247202cbf63a41fed6a4a1e6fc882dacb65236611c5c58d60841648d2a7faccebfd92e0a970ef2c7151f348b55afc244cbda4d195d8be573636c9cbcf2f32c0774b71e2f61f2711457c37043400f308378dbb733ded475c22367e2ccaf82c96dc95dd759768427a6e0905d7c054bfc5e5bbf660efd120922d483bd23105a2bbfda08b40c54531b5fdb2a3aeabf1f345897ecb9efbfd24504f75f99f8149755668ec3d9003fa89bc67e4d5f6af856f984eb6606a30b1b804ac232212a62c8a82f398a4367164636ff29859d99ed2d87ef340eff53a59d7a43d54808b230133abf184b916c0d73dcb3aa05fdbd52b43bca9360463a3d96d9f2dbef818f8cf0fda3f53ecc2c7133c196288bf340381b62b65fb34d449248f14d45f31beb074cbb8a07673aaa653954298d05dddfff526c010df43b72a057b6685f257e46a2008945a9c7f8e0d1d2011443a43d69128b8dcaff694c7fd68bbc97cbac3c066fcbc45fb4d6ea021ffeb5d4985df97c17b845fe2c9b4b39ef83fa35f0d75a3636e4ef69c6f61740be04800591fcb709eef6219e9fa8948f5f44dac793512d89175c470936e245d64902c1779a10ba107abf2e1697b068aa60f62111769db515e4481ea6aef9bd62714919735991a90c278758223c12da25eafc3fc69212203edd66d4545734d37bb438ea80abe4e8d5556bd01e4c7653e638b8e141f236103ca443debaca35b34d9827fd94e3eb2e3cff2b8981d2ea26246c1f83c0eede0e5eab36bb767578d3d9a815b7fd89a2db5f7316a4ef4532908ece0c1080bdaf5e7c057bb851a9d8716429b89b367c3ca669e5095c1ac852b13de989eade813c278e278c96ded906e8a54a6a53cec8d37001fe8
  | 23=>0x130d8a7fb9aca053417e76e8c82bbca192ee93c720ee16912d95f01edba7373ec841c44a58eb98f5d6f4e954dd58e953f029fc0fb2a7e77cd03bf2f7708170a3a2454cd520379490f6ed3bff0ac5d9fab9e8f8bdb3ba38f640ed100e6dc800d11310866ce819438384348d90b81b2ea5be0e374d53974690ca7ab3be150192d2c2961c5a56ef2ea0ac29f2c9411a9bf95dab4918f5d7c0c79e361b988cfef7f940952bc3b6195e55c90627b47107e7086991ba62c20a5551868176b1727b2ec27630792885f6303a708251064e249cca531c2a51c04ff63931ee9226a9ab7d4283f136aece7e497406a00c2d7a5f5a803f20579aeec19f237971bb1caac47dd30ce8ac07b0b82d1ccef872d3d93f26f3ae97958d3c24001300a0a341d1639887db7b1335f58731b4cf3c2195fee9af2e2d93fd18051baabbaa84e224ae5326e792da5b701a87b22ac0cce1b74ff16f8061521e1aff31b9062a25cca6fdf55c25fc0e7f840db06ec768c352fafaef9786fe87136d3efa208a6b6044299dc119d01586c1b6196ffc662fd6adc797f7fa0878d89dc6e7d75d73580d61da2d8df0c41b1ab17b0059f847a7748a33149b766be10d700954d23970908183aa84bc990b9718903ff840a23f0d9c702a3346fb789adda0914b1b364cb050c292289c557fe6143a02b7e48bd93444cac450f1a12ac1cfd908d3348873045d9ead6dd3770b8cf15ac22fb6993d742bfdc9659f4684d0af307759873f74ce5a7238de385ed1f9d3904966ca4edff33cf77a6b63677f1b26640987ed0a099bcf7f0347064ff48ad94c37cf2dbd285f4ea6c6213ef36f4858cd8e4b9b67324eefa50bd691573b4284548fbd8565783c78262de721db9ee8301747ac255f8151a9a254de9db4d8a90e484c2bed3a866289f952bdc195708f2de8f7356f1ef8bb9ad14734f551f59668a53934968fa20615da9ca5edfb0dfd2a47249e99258f92ba60672b9032ad2459dc6c5a8cfc92dd97b5d66d5101f4188cb4482c43fec5fc73ea2aa9f5d033080157466f9b63342c1e0155f7f89c8282767d920862aa8bb45bdaa1fcf5398ba5d3645e4f217cf81e0cea15d39acc0313c8d7ec6def11692dd33974f5cdcbbca32b773f353d5e1a6cf471dafc9b7eb618588f2170ed5755e50bc897df9facd77dab096f4b24c6ab6dbceb47ee4cfbd9898534c61fd319d9a2e93892cd9b7627814b3a7ba668fa38bc2265f7a853d5fb55bad4bece3b0a715d5d81c4ac5c461316167116970cb279481ebb066f9166b321c95dfb7174fc1f310b7ce9dc115bccb3cfd69c7b89b1de96d358dd89321551f47f5d59b1bc93590d32e52c6e4d537d45dcbd316cf4e5b79fc31cedbf95fa0c21411e78a877e0f079f393703be864bdd410224b608351a257d7a89aaceb04c61462379d8c53030a3ddd5c0328e76298
  | 24=>0x92986cbb8adb3dfb23e8c76fa7e426aba1b97b8d50ba6e6c21d8c946155aed63cf4f6149776891873e87f3b4b0d8b6fafc9b460528d4e0c331e0c3ef2e7a4181dc1f2bea26a15fd85959f9fbf8e20904c557108ea2e6c8d1a0c1618d7ed27c773e8928a456bbbd79f22ea37c6ac5e174c33cb6694d20644c7e79191cb42239784028bc38d47edf2c77a9b186e9122acaaea01ff1078904960133440d91fd0e0db9460aea1be0848b55285c9e38051e021e3456ce4ce93666eb65ad6a652a96bd7d382b9b9bace84db8487be8bec7d19e497c941e27e303eb3281697f9a8da475213ef5b1950da5097982d360e25e678b2754bede038fcc07dd25721ee317ee6ea7bec6b5850af60de269831f17a829b4a4763f8fe995bdd6d2e4fb2e3eef05c701de4a2cf3b89f302bbabb1eec6f64867f38ee3787f75cfab372c58c25c88c6929008887c44e8cca4897bc366689c3398e5a51a3281c9577735b8e5997f8cf467c8141812fa3ea3e33fc18b7f310302873f97fe98d79319b9562d641e8dca2523a5d621fdf3921a8b71f0b67b7570ae76d18912dee8808ad8104ea80ec1fbfccc2beee5ebef9d43340f85ed108a9f34eccbb408e63b91aee109ce1fcab37c763b4fef7b9cbee8abe8e0e3e56dd9f7682c7d8145ddddb565635fc5d38ef5907734ba4d84a58a21aec86877a7754f86c919a8d0ec802da7f75080296f702198a2b9dc7a76c98a33f7677f56885a81b5014e6dba86f4b144318c73b403f87901ea8a2aece917af83307a6d2dbfa9b88d520a4783147f598ea98f6cea507ce614c8f7265202ea939062edc46e22907e4f819a3a5b88f8122a36acc3bd5872143e32b5da239ecf1b26daa03ad27a9209045c32986a39bae8baf6a2778f4c0eda91bb1842181af3c00108d19065ac236199473f9a1c3c5bd7b058704df4735a56b82a48fbc949817f1459a9680fc305630d79eb64b600e1a53a56a6d9ba9de5641fc2a4f88a0411c5800822ee76d12643b7613aae033dbd195e3482e947f4da63f797f36c73a636c24f12edc0e8a12e40db8f59fca4642548110555fb57b121f10318df05d90ac3e10c45b9d7303f3284a152e31396bb3596f082688f1b5f1c270950156f4a6689fec30224616c31149176f9545933c5b728dfb0b3f133b2dc31a78fb758fd944a330b5c2d53f7aa47f1078c7aad8f4c8862c4fcd5500a8281388ce1d85bdbe0dd3fbdd388409f313a7a9b6fa2017dea06c794358ca3f045a9baaeb082145a539db74c5bbfa9dd15b0ecb21f4a398288bad5970d5de3c665c11f77af01092fc1593d95c9c8046af4328c48f915eba40d02258233107c15d1ff8f4bc1d3790aa292298a774881e448cf0b518b45f476fbf9146b92f5c4da33fe60f353b0ce560c83707e8342479049f299aa2525124403f69b4a65fef4f704a7292bee7
  | 25=>0xfa4f68ede58f23c1902b13251c71418c99f35c7b313cd01f0abbcc9417a694dbef415b130e0fd04dce1967f1f6324b03f8561e3715b89ac7920044af849b2de8b6aba33ba12114c3853f0f359af0ee6c753b353a29d58d60769d13a25226a9c27acff10452e351641da1a0fd100965ac8f0b048dc5b2a06841a71e7fe0e68ebdf1ecef57ec9ccb44414139a358a12be5eebc7c59b685d13b7c80b787f452f70fef871a2c6343d5f9ff95c792c005a609f792558b3d9110eadb43c4495f8dc6fe078b83b1a2cf3ef8ef19b3556f861e58b813aa8ee36a24993fbbd24ca868cd529f93884672a69fb907f8ad04fd38ed304959a851f6c8d41b180a729a16bd7476bd09ffc692644849f35e1660ae5989684e4f13a1d44e0a9532240fcd5253ad6810a8a56d806731c8ebaef4a236d882cc6cb30292cbeaed3356e17a0a2638136961c8ea6a7cacc7694189cbb7542f8df3c99821f2241f7a2742f0657ecccecae169da1fc3b1f4572ae407b0d98b6d408c0256b1363fdb89abd0e03cc2b95dc556eaaf7e24d160a4c178e6e253089c2e5aa6f6723f886eaceac27e23c99eee455bfffdf743867da91dea6ae486b93e2f691222869606a3e02c9f72c4f6148517516b56baf9ecfef38aa5ef430a78c9ca36b41ff8bd9c20b8668e80192484580e8432bef2af616a48f1af76ccae5010fc4aa1a60c1bf7abf39f66caa521579343dc7c479238514e09db24fcb9dc1c3fd8298704db6991e2bdea30705cb4cf47e69bab5da8c5113132d142d2b1f5deb738dae01fd790ec69a1d82d4394cac73bb18c7e6747afe8c2db06f04b77e09adab10ad2f97ee3e6aab47f01182fd6ad73a23912bc8bdcc08467be465ae2ffc8f4a45a791fec164bc657c3bbf5c45b21bab25147f2c6bd3bb0b592874effead41d243def3afda4bd06967aa25488d956979f1d80ae0f6a8f6e830023131cb6251057591a35864d2a0c12278354e13364bf4627039f83c54bb09c1be788335cf09c52adb8fe119839613a263d53d0f03835df620c32d9c2a53127fea8114f4a9ab92181da6e32b97721a90b466ed870a5761b0e0fa9333120f2fddea72487a0a90b8fa893a0cc2001453713cbbd5e81278462f909643f1a1ddabd2bed88b4a3278d9478e0831a6eb0a555b615159083b66da9674308e7bd8b8c177379a217bb7062165649f501f2623c39cd9ef709931d6169117225f78fff6f4f040f670fbe2c69ef1150e06acd1d1116ab7c4cf778d10a6730d6690ea5ef04a36c5366b7b4fce4bafa87b51484d9ef81bc8c9aa07a8036d7d3db331a68ee6e2406ec863bfa5ec04dac2910115913bda68e1652f2a42670bbbb5f3916f8228e4be00bed30619c6298368bababb428a33d9c7952d48eb648d9d3c82b8ce636c2527f7dd42d68422925a929d47059c888ae92b432cd8ed6fc230
  | 26=>0xb69e7d909dccd0b017df3ad50930d63227e70ba2c0a6470859aa696b44aa2201edf45a2c42c88250fa879f41f190e5b6443d258bf7420f5006d7f827ad7c72229f890b271719b606f154af699101477de14de3c2d4cc5f259b6bdc1d85eb7fe944057f72fd8d32bf50ccb2959391328f5c905f513098719b9c4126b592b189219badae761882dd6106154a72202ec803194afa83184dab3822e0c66e6bbfa8eb9f1cf6bdbbe64d71e3c81e21ac1146de19eaea774abb0c5da6277b00a9c0743e731153d0e5bf7b529806da6906310a45605a73d49c419a74aa9181648752d68f95ed8cb6eac1a9371e7b164e4ec25c73b6e8a7aedee9461564f62d87d583e74b4194eed39cdf009bbec131d8dffa1a8fa8834f5e72579ef791202cb2cca9ef0e9f9314cf1377c0519365ee402b7cc4d313ec59047ae568a45bb8f3813b941ee650e8a7f4ee5550f2b0853e4126cde3cb6eca6df2d4e04527bf94ec0a09e2876a81a3003a573c4fb48ca21441ac50841aeb4c30756187086b80bd4d023eb0d25107f1214c028bdff71665e39e8272c84026b6224bea65b4fbbe7c6f887ad0474047aea9e7a56a2ae07e4c5847ea52dce36c9c9a1fcb8addd778cca5ab6b5be872560faaef704fcb072c725f8d32b1c73ce872eafcb4d13beb22a09f0e9d880452511a94c6ea0841f7d048f8a1e97fced6bb79f6f79dade268de0625e8f6c6913fe8d12917fae5ac052abe366c3a6707f434ee840e60afb4eb08d0adaadc9edb08e6b92b40b58211636d84e7b57a5828a42a94bb0812ab841a7b54b85750875baf5dfb0f72640e0b2af628da6a3ab55badc2f1c3540c2141c382cbc772e70eba910855f4f588023fb5e4a56f31bc875c7fa169364bace9f2de4b048bbd98d7309e92dbc38150cd938a0348490bee985780600a471a160d254de8810eeee1c84082da5fed489cc3f96c10fa9ff34d46af62face62980b88eca2bb2d773379685bf9e64229e4d3eff5454b2a4cf4b8beeb690317e5543db989117450a938c57760563b982cfd0dd84b8c2100219b3a9fd2dd6f32f20a6c365cd03cb5e3939b97d65887861c62ff73911b56898611e0aca1e9ae7330fb393dc928913840bf39126f35cc17c453c5a5abba945cc8b68f605b8aa7c0a8102cbea51b3757c977b5d65966c341016430fbf8313687221fed05e5630b273aa1f0ca84dfd4e485300e45bae57989397ffed003e4f820bde04908e5470773f66dbe0ef77fbb306049f914cf1501a2b2f305d526b395f582ac593efd878254f01d0902e19f069306240d5d87fc9720d893fadbff4c50e29c92dafbc5dbed0d210c9a77daba1e72b67365f7fe90160cf35b54e86aad8c3b0ee000b41d910ab34401d411d5cf978012fd9cc212b2610544f9225bc2ab46b005bded8506f4786322310d1fdd1c5a2089de7f5b1bb1
  | 27=>0x3886b82ef907aa0d65df35cae48ae943b483e3e2851b1d0b27140c5b3773fe317e38007e79e0474a0696b0c62caca4bed25b42c368a3478845e229981d94a09db99ddca6b231b9c6555c863ead881f035e1a5a3c0f97bfb774ada73a079e4368620b6ee8f9672666ba855e450fb955b3eba292184344f0a84c0fb3363fab376e5d47fa4856cfd8c9cca3bf66ac5476e6efc64bcdbc64423cdb009e0cdcb2cd624b82723b25f65b32b80381b230ec5851ff6afed126902dcd2da8b444e6c28bed789acd1b7a776da12b106cdd087b8c806bd1fe86c707910ee66bf91c600420fc1c017e241182760eafe92d6a83988dca24341a765aa12ec003c1b5167bc59303e0863fb1db5be1de51fff8c74f8273e8ba41525e263d67ded05108528e29c7cf12c5bae419f8b63170618c9ba262681af97d6f080271e6b3b3943db052a68858356215a07c97471bd99c0546fc7996c6aad27a1a431d82d729ca03073374e9cc569dcdd3e540260a2059077797e55cdd6ba994593e43a98ff1de97aa39b0819fbd2c9eca877ad4e59e3ef18967ef0e218cbf155e4b87dc4cc1716e9d74282c9d256a3d47fb54f6d53e42757fb6f276d47fa3161fb4fe38f1a6f2f7873278a29cf59c638c375ba14b99629e1a45c5ba421563cdaec49ac0e7ff5a063cfea4c45eeec55eff6198d22b8987dcaafa779e2a6180d392e3e333a84001dca40acd9a867e4b50be9f3737f7488b971b7e6f886b1a2142fadfb443fd417ac0f74a457c6d55c01098840bc21f3671f38c018fbe462a1ce177fe506c4a01296a74f2f64580609e27fe58a0c9a1166dde4e3c45f2316a450aac2761895769648fe58a7e968e0e7f63a857a3f6bbe9a2537937ed2c2e3a4486c1193f5c069b4b0978c1d09cac9e715f40bcdada434c9e135224dd7edfbc00baf8ddbd2b2a3ed0ce4ea02443dad9b287485095ff9e5d7e3302b8fe06f421418a0e5d757f66e6e7c6493be20da296116fdd76735141541150df2b70bb5b10b1ad0aaab2f9cd5a1e27f90010a5061b833d56f738ec785d982154a38f5d52ab4273f40d93c850a743bfc7ec4613da6dec1d0fce8b87bf1a6894740288bcb77ec4db545ef1f300c5e7fdc937e79f70b3ecf57b71b1341b9c82fc51c4fcc74c6507b84d05e64c0a4f26c5b7ee0d9e6ae648d0304f3ffe7e8d1ced98fd3f71117e571631853b49fa2a1fc658ed627b07a8e61a0a21f70ab641e1ce59469fa265f3a4e98497a8612e28bbf1825b3c94d2e08f51fc1c11e8c52d845afddaf240483a08df6593b5b1bd656736d7a050cfd625c3092369efb97d6ec49023b78a860d3ed4bf438d7db2e30d8e621d052f621df7f8905411fa3b7baa33f00dc925e844955f809290dfa055e2e81edb3cfac412134d1c5f69410b95f1494789f79d6ef973ca11e0dd738080175075db9c7a0fad
  | 28=>0x550b57826da89a67d474f43e9c032f71f57781a485dfd05013046bcfd50e4fa3f3b0526a4beec8df3208a8c8df39cc9dcde449665b1edc48f33e9f4c7ac0d43fc6dbe3a9ddce82eb80f02fe623476093e56fa09acc381aca629a9477755426b3615a403ac34470e267a02486cee67b329edc4e76f8545a0c49163c58d5cace4587bdfbc757143918ab01c861724a5b544cf08018f9089c73e08c2119d048f570a443d029bb0894243adabe91d8d8717b8697c2e71232b67618514b71d336cd5151a4bba03a800f48d0eba8f5e1ed410c98cf22c7f34d9a169d3ad46c1dcaa7a816c8e20c3897f0f194db25529b3fba36ed32c9a3efb21c547505f9fa2e70320d74f0c30b581603b7168080e8e62b295ab25209c4e829520cd7c32751500d09d0d338ed3bf047e02f04ff6feba9c4a6e655852748f43af91505dfe5e71be28abebf88786545720f3ca3e9ad84b263a1ace4b39c49ddbe6249ff86fa0e8e4260097cd3290ffd47fae15509256301a7bcb0ff61b05b447e02402e4f6d7fa9841c24a96d3702da170ebdb4f6c23e4bc8e3000a58a8006be9032b371618e35d943d2d66810d9a247786e15fff097e85bf16b736156301ff666c45ba759c6bbf5e67865e076ac32340b7215236fc5b90a94120211fce302014120976ee01ed628b2dcc3b68caef015046344c05417cbe603a2ee4e49153ab3ed8c209bca9bc440bdf602439ee066c99bf239bc0a433693a8e8388da16ead5c83839c5ff0bfec72d329fb3b8622ded8ecfe298c2527ab233bf3726e8ad98b0406cb523504b0e8140065b651b80f33550d3b4ad1d0859eda738952c2a59386ce548a8af87da044c571e60e05a75159651207ced17fb742090d68ec45297968b263c147154ffcb5a8ad7d237a88b5aacee9ea378d9c38409b424dee59a2c28819cd384c0b95acb6f774eafa87d4d0f19062c15d218ba7378283e3e95c7e9ca6da0a1444032d12a8e026d526c73663a9ef39bdbfb70951681a46931c2fcd0949f84d739ec711840b49bcf048e57bea7ae2faaa91d7f08831d1b43005163da8e470d023ba129633b041f0996f99fc0edef2b2cdd65359ca8daaa144a75260fe1a086e39d6e6b2d2348dbbc10492be04132de6f6abb531d265bfa17c665248859e3e157ad276fa754cad84f3cd62dfaf3be858cae0907b79f4b1a7721d221bdf40c521720e5edae839d79ac50ca5b9df5476586dec63599ef3616ada8d8bfb619b0f37d4f91b7a886f141e341f0b7e824b2b1910713b650c41232a09262c593756b6ca460ded0b61360a0425b78865db73fb2b455fab595f04c94111822d9f96f638af184ddbdaf06b1655139cc8a922ede2d0f489223c69d8fad2feb8d46d5d282b05d302463597e89944ff92ea3a257305542b3aac9732fb71fdfabd608645d663602c186de01a82348a5f3
  | 29=>0xdb0168b5b1799abeecec577b7abe938f87ca135ec6ee760288a3a32ef1fd7a08e079d55ff1680c05e4d61c8d1a67b7a5ad77a5df0fff16b9eeeea219b3b5bc9e8b2b822de5f745102844d6af2ed01c3b2584ae09d84534299ec4d1867b3e3ac56028f4ad18eb9aa52a179f277bd75451fa7b71a929d7cf92498b595395a99f15bdeaad8c5c799561a72e83e29ba13a330f7ab4a4ffb48490048445e8cfc5960cc482ce63f07062e5d3c51feb9ac1bbe16395b327791175687169ebaf36e7c40f3461c37a512fee7cd6b0949a1c431e83ea0ee2903b1534d0281a0e026f74d61175264ee96ed3441f98a755d04a01c14ed895f2a24c3d81fb8adc752a3aee85762e104b233e6ab4267b6da64970b4abb68b4f7621820bbfc11b2194dc078652505c5fca4ec916d60fc405c77863142a015215d9ffd9ab57c8ec65e61cc6fe2e2b6d17a16a81705802572d8eadcc434d675ee9659238f3f9d3714a069ed4c402060855d3dacd7beeb4e776776cf8ba50c383a082480be3bf649a8129b9b3a40a4128583a1ec7707a4815db2c3bad874f87a67c01c2645837de0ed2178c710c3bc2103557ab389a75b700b45432a55dbb543e5eea83890fea097848ab5e3860f5db9ef7390d9c8839468f92b7593a43fb53b30692d82db7bd8a6a5aa9f63257aa13e2e69b0c0fe53ba0fc93607fe79b6bcf86ef99de65b402498039549dd28e0444ad8dd57e77334bda6c6ad7038b3358696ff72b02afd91c94ec5a3caab83b97970b3e3350a56dd9b4be5f5abe89f924cbafb7cd3b1a2cbe9df0e6c21b0c7c8c413f6bebf1c58fb68aa10dafeddc838953e75065cad6db8a5a119c42d9a8c998938d4ebfb8b6e0fb778965cbd68892ee616b1cce12555444f713d26c34648500150e5dfc1a313c4b23245cf276c5366619c187e7e4f89b9b389061f16a919c9bd31aaf74da05abc1712519163235c689dbd589b2fc34cb5c0e7ccbe1617888aed9cbb89b179c1238ffac6b07bec1a8baa18e1164ebba4733e279f931c87a79bad821adbfe5863f0fd50291d4215c4a749d6e44ad7c57c0d87d1a530c7597506b21643a3547a60d2368ed91baf90bf08cf3e95c23f66c750570abf6829feb265576c5c8740a86422cc89131d71654d5f531d0a2cdadea8c584f5b17b74f7e1e6b69183cbd2c358b5909ef3950db7e8a2c72e04a68fe47e8ad7c3d4147c26b05d26ea10eeb5cd1008502784e37931ab06bb021c320276f2e44afe5033a41dcf5764d38272f7516736eee35d8989c596dc0302bcf4dd3e428bc9f57064cca4a0c3c256652739a2b7a645e12f156425e62ae3d1f388b68b0debaf810024e48f479401d9a30bf29ce2133357ee731d2d20a7065b9ec8003f10082ca579fe41fa9775977c8dd249db06c4d785157c586ba4a1983ccdbaf93e920b086dc967a2d4d41213e
  | 30=>0x10e00edb28f92c4590d96a896fbfe6755b05c46a5c298b433e940f9f5b89576781d57d4ab2155a56385f0474a67844424007ee1a7d4002427c86c487367682652a93840306f84b980514fdf1b1a20e0de071d628e36d74b3cbc9d57a8635dba526e3a98caea9c7cd25bf3a0ebe0c602d1b1ebef0615fbe121b4ad4aaaf315c2a5cc8c2aaa26167f026240eb133de2ed4eef4a28caeaf3539bcee3b2c62a3fd65f48ab97649aa34c211cf60114cab407caade91f704b23f07bbed2f673cf647bb2f350cca356672b4c157f568aa87ddf07f3a30a866635d820f4aab7a506985d5148caa9d326f16bb726c29f1513df9ff5572786d123c02910f72671a4b71bd8bd23453d8bc8ddb54424d1aa09b1d970a8b6ec12127b71cc3da9379926110ef0a45bf8daae61ffbf436924dbed541436c9ac9bb282eaaffa8fd0d4760bebed07a4a95e25f15f94765382246cbc8b56a2cfe0b303f36cca0c40b239270400438e286e6232ebb1415da892d98bf98385c0c7ad946987ed0e1cef9615363ac24bc540fd27ff5efa14b063320317cd96360f5f37ab8b24f5510dc75e1ea6740fcc3b83ea5b16150e97eff4908b857d9e7ea753168bf69253dd6666d246ca1ecb307a926bef660a7de7ec2dcfb43ac46b73a7bd1a475619756c6a6c16c78fe5db8a768b502832ea670e558b506386b51f368665fdc16b03f38f74bec3aff3e30b4f67d8ed79d589696dcad02633cd9ead91402fb30c9bfa761d4b82900f1a81e041e71dda08007c2a05042c278dd52fb85388ac4fe2f65aed3eb09c96154cdd2dd3e1cd849ce0f24af01a7f52ec3da2713d44ca335514aec0fbcf952a66fcc9f39baeb7f04e0e217b2bdcf633f60f0286bc87a34debb8c56d4a3952d088b964a88e43f1a2ad9f0a63dd2161c4224fd6f24af8a1b840658503b12cc1752e335e12c2285cba8e9a5944591e7d3f991862647c7d40ee00e900ef2b12095a54647d867730496cccc9afd06a10126f964e09e8662466186526aace5f8d2ee72256d5201881eee15a0b16b83d871c6e013e74f4167d502ea15d941943528aaac0e65ad0a8645077e9a89e677d113798be9c710e6c477b6ef2c233facde6c9d8a53d29afebcb9538bbc9135f7d7a2a0231baeea2a1c57eb6b2c4b1323903c41159ca8a44b2ee72abf976a32fa3e9c151f9fc83832068d9999b909a00dd8be1259276e973b48c1cc049f30b33b855bf09d8f97af8136b8ab555c2a6b594eba064f94137add3b4b48599b9be11985d624be4af7cb2a1c2cf9cb264ef9706215df888a60354cd0bc0985060a4725a36323f0e07d212149005424ddfcd916b8bac1b6a90bb7b0760a04377d0a5171973368ed316024299890fc122055a666350279281d8057b85a435733a05aefba4c5a065cfeb86795bd19e95217aa06ad828f056a7a6e06d6871e
  | 31=>0x1c688ad31ab64874e3b1b11d4019d2102a3af37bf386e0a3e1ef1686028666dd53cb9bc9a2e584431ab9c2901d23bac3b79349d61c99c04b9c71264b3061ff61cd0c3dddd911612629f6489c2fec3656cdfc43957adbab78421befa94e551200d47b173300dfd92a1aff98d294c1a90633529e958ea16bbdff28a8bae2e7bf8d73618427df0814396bf46701aac4f4469301e947a9719267d92d12ca1fd9afa63567e1b461480f159a491874204c995e7a9b7ef7cbef21fa3dc3659ade52a71a5407ba48cfdc37935631fb252c0a6e959e7fc3b6ecb04717de68f8472978120b378e2bd553fc5baea5cb2859b8dee28ffa418cf99e2cd9c03ebf0dbf95e2e9b8b4f8150d8581f0f9276110f64112bfe6ade8c568782aaaefdc2083b171b544673a81b3562d5f8ae797d816667f53c23acd7a44f0636064cc248d056c508ea7b53586a7e191bc8008cedfe9ced62d0819a0f71134aa98448e65f0b23fd09529830a26bb7b4d579a605ba48f2425f5eeaa0eacc3e2af56d314a287870aa1698b69ed6d626527bc8c68299d51fefcd6681a53dd9ed33526c6564f3101e5a1a84bec1a6100339b76b69e3beb7e53438dd8ba329f24782e21bc12c8f43b4b3b7d38b76f41a19b1a8ffa5cdd03cf3851ceeb783c2bcf29e5e60d1f73e096c1ca4ada4c4a0a75e26b33b09ca67f298ac944e936e30a89115bbeca8b830efd2c787e1468a9ad4e8edbcacfab24dd99fa1eb10dba85619aa36aac845d98038bbea76f49c42c327ac9fac32c70d3e5c62adbc5f774ce7304a8039434746db9a606d522bd932a69383012cc284a63423ac4937cb592e36916ae649b695201b6e63745c602801746233f37fbcebd7b65d133cb8d6dc6c672e113b8454e651540ce8becad6c266e92dcbd533dce72d835a53ca5ea71ce9a231f03422efef50d79cb5594d25f8f72ceb95699ace55d68139620fd565dffea5b6d5c42ba8fcf3ec18ed05a9e376e0c51c04978158743bf4971204e12f758f33965ab7f075c1ea00594ccb9847779189a05023bb94b54abc592ac08240d0ad284c613a48a34d5f391d0f2a5ccb151596e79296226469f0fd27caa4d79ea57ba90e42c48ae895e5f00f30ae2688fad0b954e7721de8bc4c7e785645362681f0916ad16c1a2a55d5f0fe94cc1227e5a93616d2845c665a4924fad702f1cd423d99937a1af1d08b6b5dd6a8f8d8c9ef7023183515e3e564e88ef8586c378696948106e76adb11b7ee90df88d058fd5e4744f3f3ccad8f2b769879d9970511124b37a752d4e7c4b272d166895b63673c4177c28c34fcba8b2f861fe547c564fb483ffaae531e98c01d9bbb2fae5518a453a698dcf17a4c41e48811b769bc1b28bfeff11073b459d878a452c87a5e5b7662e88d0b189c73bb9239e98962020dc34b97957b3897d34fe194011f53978b624
  | 32=>0x6a77c6b34ceb66bda445c50fcae8a05fbceccf5aa02690ed74bf675905021dc420e173028217f87b67597dfd6a85ad9c4386d80a754a2841eba23baf36b8dd783ca4a606ba24994af4933bcce0bb786eac6a1441c841e69b984a2360500334033204dcfc9674a2287cfe0fd16aba500a1dc309ddd3437655cebf08c272ed3ccb91277a7f8f4df49595d69b80787c5a84fed0d8ca03ebdcd16a21a6875d0302ded3bfb9995eb60e79e4c9cbd0417ba3b88fda5ee456047c14fa647958dad0c0e47ea8a9f201828502c8ac469c39346db286ad1e3513edf55ad0765607e6fb87b91e6a0135890b0cfb7ef5dff0ddb300a1c286118ed29691c4bfd4f5ba166ef40cd09b9b2ba3d13a2a4c639ea8b492c5d98ab96637c42f61a32cb4b94fbdf9cedbb2cd59bb4ac372587ae65e0864cd3f9ddc2f56c3b39b0e09581f202fc7ac71adf59798f54df4fc7f73064f2c55339e719e9a658b1f42de0403c257e52796e30ebe2929927462a9f69df0ab2e3128e2b9dc1bfe1d1b2d9b9283ef04331119ddf50940fd9e726612d1c12557e352b8c60533186a39246aa0a649dc73e1fd107656833b7bce6f1834ec39957a9e5228325670e36a9659cf54898e29c3a7cf652e442994b15ea0ff289d4374ad7733fb8f9f04b3022e5e74c153e8c2a901878564e4b6efc892afc9ad94b18a7bb97312c0b84952bff5fd15f31a4398fc386eb08c26248af508075e3c7ac1f5ae728e39b2fce4d05b6c0a5f104b3144f8f8d0728945a30a390ae1e52e7e8e3ab19808e98937b18c3f656d91adc0627bca2e3ce26424c905e9fc45b4adac8810eb8122f5716733ecaf023ec77e0cd7f3c68a4654c830d88f8b784d6f6f5c60c352ee346f7e3396182a78164cf7a108faa1c49173cda3b387a9a0dcfe5bc4cda69b312088a4938b32ed8f3417ffc09566505e2ee0924e9785e0b2b74c4c59ecadb84760a7ab59772afd9985e1edd092448d4f80c2e26d52e9202321adfd5b536a0d361c9ef8645db4e3961c912e58e0254b79a2a1db7be7ae4cad9e181b03932bad1312b86d8cfe8fdfba1a8af5a857de01aad49838668fae9828886aa9ecb7d2fd8592f327aa28e96e826f1b605e0274ede607a897f2deee7dd64304f2d8f472b1cb29435e483da485235728e2eaf05d9bdfa0cc3788394067515ef407c6827daf9031003726fdb565c73ecd0c6105afc3fb858bb050a2a424db97f6ba187e436775383d35add1f49add0d2d59f89df3f0cb0cc5f1d463b823acc93472d8b6d2ee40b2b1e0063633df348ec20d8da73aae057e992a270eee62e5d39df1ed3cb1f2354ed8532b42db04448df008ad7e456c75f6e32551ae602d475723882cc60b3824e286de8f7f196a4295c83aa28d36d5bd00dbae7567c219484edd4e45bdb9bc71543dc4b40c276c355e42abc9843fc0c11a9e38b8
  | 33=>0x5203bc98d635e7174d9c442fdd069cb36518270c0176224be48e74cb0f61d87426b3c361414ad673f3d6e7404d904615a8b2bb2c7d346119e0795208649ba2497f733a759b4e9d7a929fd1ed94f5518f39c209c1f7de323a2a146bdaf73101d4d9cc277d3c23a0e2448f8dca5548d24861919f148556385d346b88c6747a8e1450045a0d389379e5b5214e87a726c7d3b0b71e34130b3cc5d4ccbe4a2ecba292dad22f05808c43df523ebb72c2f86072ae7e219f3a450fd083bf9c8fc7b93f6e46af5a81c6cf5096c189fb4c38a86da3a24e84a9e6afa1071071c1f6e2f7841b0abda2743ca5d446b594c2719f6361fe7037361f35812f3048fb09aafc568458418106a05267030805aa46cef7a449f3eb7a3cf1586fda5367963c90b6e7ad64d8521c21f9168f8b8c92d2cd63c6bedf4aa55e7b81353d825443b91dd309a81174ddd05c3844d56e381443319dd7cd603b1aab96b909b73ce96676cd783c578df6bee9b5153aaa7cf8dc483de1128b54ff9791667ba24a5c15ffe4639434a18e118ade5f099521f75f91a7d9f47ff1470ba5b382ea277ca96f7201236a0a0ebf0c5da5acba7d68e761c26222b7f6654d7bc19de8bac92c59200e88a02f7983104a8430d6102cc4865c18455baa6d2aa93693c40f32683ec42138845aaafc1ab1baecd94d8f71747a89efe3df0b1291b5e2a5450f58d21d0b207f939678fdc68904c8f2bb4f2a26bf19486defb7f92c4f6fb54d03174032489087a0eda08412f1a806266b6974f1bafb0ceea25f8e8b21d0721fef6a5b010dc9106d49df96ac541b350fc701ad31f033a418fe77b382698c12f3cfcdf1feac665c494f78e855b32d9528642ccc2feaaa1f5bd6b0987ce284aceaa5b05e1a57a568fb11c4f2182f5d07418531b91c2bef214232d2cae7340dbc771781f1b2a6922f548e8c77a5df84942f077470b8371b8b23a81bb04dd071ca1d7002b888de1971f39ef8837bee2ebefcb27f590aeb3ae3e7fd8cc9367e728f9197694654063630454aab7619633451c48986d3b1835ab6f709ba900b030e52c22053e4613b79c9dc562a8a208fac44f93f1336f6986c95f0389c38ce5e2162910bc981ad71c1d9f16b926d4ba6096e66ad21d4823cbe4f154838546f90723e324ed9893a3069659b12e0f8f6f7a47ab33888dc3175291fe414f0e1cdbe96428f00251457405dcb70a521e8c55da2b0f7e8f451cb72a0a47b69abfc65760ed34b26f6e97b1ed15f957c24e48d89b495112f5cac5cfdd7a368fcce66ae725d34cc6f4ef762fb320257dea08b39e73177ce8a50ac6f0a666360a03adeb32ea0af40a7958e4cc24a1134c7796c1bb2a4dbd6f00b742e05579f9abec7c61451b1a947d6d97e889aaabf206ace75569d84d06fcf2f667d6034baa4ca4d069241a2c741fcbae9d87b6dc21069e21b1b75
  | 34=>0x6b67eef5f577164da566fd7c1fec61cca7eb483cdd71876a6de8c72cfc2074be2504855b1b344725f0dcd6e703baf55b833d22dfba2e28c75062a92c23f8839fa72477acd913a244a79790f47fc363e2092051aca68c26764cbafa7618a7eec8bd0e83efb53107b909aa2f954bbcfb4bf11cc440e91ba95b1b8af1c307ede4f91ebfae386e7a29c4faa108a93e6e7b77640f9bcc17358b4f188f87ecaaaaf40fb6bde1345d94ea6eaeb08abaea9b0d2276f1c074214b9ae648aab6abaaaf06a525cf4bb0c8595f32a9bd0d6531ff1f044a29a4bc939fb11ace743e06a610534bb517a1ec16bd7b38ddfe1f132e0bc5464080e0b8a47aeed1868004fcaa8a39a35721e82235e6abd753c79a210c0d12017384ce3e0b928833b382264e2933ab95b75fda837174de84fd28271693f679c9e4978f3bbf506ca94af9db985e2564f0622390b81fdd8d813db4b35f64a32bca781c1591421400580ad19fd19c0b8032f7dc393cf322c65d0eb36d1f4b819a9adf26d9e8dc0b4135fce9227fcd2d75d9589a2b413aff67d116a87a4eb6806372f9a3bab4d55846d7b20c5b5f238fa4c045c1e535456bf41448781f99664af03e073a4a58057ac55e2c7f94d36f274241ef348b98252e29385f703a2d8637a381e195e2b3d259acf309464bb0c07f756ff4e3faf7e2d5b922f97578d07e511035e8739e089536d104368b9ffb835fa7de3777b99541a886a8a6e4fa827e1340c09649afd73d9241a37e3cb900ea8b48e2c04e4a9353d1b57e126c80adf9a177d4d1c80ac739ecd60d56c2d688830bb4aea3a8e129c9ec39bff83d57a3ee4f6ea972773dd9b9c88c4d1bff5e2079e568413b850e6f1a9057df390b6aefc09cb18882237a72eae913e4cc26449984c65f55c49c0413778a1a69ebbda3fe9ea5dc691483c54e0720fe4a1d0129cbcca80eeac5338f5a3a185b3a1a18f909459de6cc852fbb8c51748f507337134fbe87fd68825e95293461dc3849e97f0434aa3cc899775f3305fd72b98afbe1bc7304fb17f72db429cf7bba01b068e4eed41dead0b82f567a876aeeab721719bdf661e0182b718ef4c54297ba35ace3719b956968de45640a893c935bba43142b05ba3b004e4edacb0e9dfe1bf667f83be8bcbd8241ff800d60739ea4cf5b6a2a262e43d4db8b89a0eb1329ca6784299bb93085a1f6d148a472474d46434450758dd4d2e508c871da38e2e3b160cca25276b4a8637cc08a20d805c8aeca6ae58728826e87723c69d179ec59a794e2b45f0f9f6e1ed51c593813cae1e2ae2f3c649e57aa3fd862285a6f200407e20ffcd17133726d1f206f9ec81dce969bdc91b0bcff72fc23e903cd584d0f6724b144419dfe2169d110402befe086db0e4410fc3a73d4df2af4b52e9d8e3c2b076e20d5a9af533bc2676affba05e06fca7e495fe64a2279
  | 35=>0x793496492391486411f8ec72371a8cc622f168ac52271288c421f0d8642e15098441e0d058240e03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c360b017ebc5dae972b85bacd62b057ab95aab552a550a75329546a15027d389b4ca5d269147a3116874320d02803c9cce471381a8c05f2d968ae5327938964a24920864220900763311888361300000000000000000000000000000000000000000000000000000000000000000000000000015594e25e2132bac7db75807e8b5f4f9da4f8f9ac773af51c438ed612e014a851f90d8399cba66b276e058839d7b7a6d5abfa5126ac1768c64b36f413a3d1d6652e376b061faa9fe7db7d8dd650ebef1aad7b3b3ec1070fa7571448c1a536afe104606575debec38eae35dac275d764109aa4ae8278d7861a96aee8b291cd2d7e8e03e1effc1177f78e83be884dc429a952e7de6eb7b03ad766051c43e99feef915a717f357f94a007f2486210a84df8556b41d57967a3ba8007c79aedff0cf0bc9553408b93e625174051633d2b86cd9ff33a322b6e7b44b112f744aa5a57765f370fa43178452a5634549714bd2652cfef229550e918d7a96b57b3e32c5cba5dcdb17d200ab0c16739aed16261428e0b1c6540c54a0a535084d337879c34813c6f2ee9197f8b9f1e28b5532c7bed39368e06d52a49ebeb9750a5ed01ef14324a2a3c5dc76deab8564cfed5076716b1ebcaaa603a1912189d41b38eae9a0c32203090c1c24f4e00da65fef4c0e1268ae070dc9482855496389f70a9c053aed0cf5bb46486e306eadb8fd3a75e04229d0dcf1e8cf1f1a04588e5d045c82764843abd0863107eeed9a516aac9e67e61fd66da54c1795bfb1f65a00a198cc85227a230a75a833f9286fb228aa6044159741ab3b520ac5111691ae2245a8b5285da842c29b04216e65b65ab2270519aac2b17ffdd8c03da19a415db970eb047f5c87de3dfbdbdae19b61b7107a6c9ad9afe6ef63c7a1d9035f0ec92e124df8d17cc6b7bc806f20cb13d35e4a4a3ef1f70cb997894ee842355f409eb219552675bc7ce24b6756c78bffd3934dfdb538bba39a4e8a96c89d0e688cf03b0e0a58f0ee058697f9675a12fe69805a2e9f1826dec2e4e57fb1355690ce6098b5433a7259fbc56f81d3cc28c44bfc6fba19b64d3a6d58d7025a72a652debfdd68a4fb47e7ba3fd484376354856463ffa56321e162fe4a76390563c6b3d087854c2499b834db12ebe5e502aaeec6782eecc619807fdbd35d697f65d999ef7a1667bcf706d83492d53e55a1afa294fae00d13ffcb5204a31c6f67d209b160abb9066d27c52fd4f8004df257259de2d7dd689a59909ceead3edc6882cbd1bde743c4825f8add7f75
  | 36=>0xcd008183860cc5e004808006c0c5a00560c52484e34f834000c044a001800460004000042983e403a080c3600004c000d943368100000302e2a00601000274018221e500818000044301a1610b012200c3831680ec40a20060161ac0000080200040800a808520454044ec84a460890140011311c42200c04143ec03a007c04601954280036406c0c325c382e2c60282a284c00205cfca4260400220100000048f81424f0200000049c00881e440c1a349014296c00000c16981848005c085c4c12507c0400fc0e240a0600403800180410001434140204080418012c0014a8284800581804084a241014c828107046141808420408a06c3578643e08080090343b881880003600002c3244583c1c2e0c0008040000740c041c2a982c260804481c5c1400a804225c1f28003c4c004000241a4400168c0012280e0020000a001838cc04088c00c00068101018004464c83006026c3570342c0004800c2c00201008043a00b42028944020bc1cec10000034a0041c0c360010080910a8322e2a001019386400787000000000383000442400040001747800001c0c003c2610b440041814d43c2260087504001e1a241604382554183808001014120000380e080c2444001800d184000000000434340aa0001808002c04003c060c0338041000380818000001085a04002c08102450493c040434200484e018100834342c383c567838d8520044184e4a58000854443000201030582c000800581c00983c0446000042143e003a14360038280032001410042e343484700000280014082a261c0404040008282c540000221e045c0008201a2c1612046c180e0c440a140006000200180410d854004a18080c460008188414144200102020105c301088000054d8783e7c28003a0018364800d8dc322ea82a6d8c2026048004240408003c3c003c0c0800b80c22040030002c14002c080800683418000c04041e541cf400a414741a4c0008d41004347c161234000cac000e1010000aec4840060000180c1c02200cb14c323c2e0020e00020040068182a48280c243800102600140048281420009c0c140410041c2200208c040c00381e71c40804100c0010140800248000e811806810bc0804140c158008641004bc10000010001a04b00064000804245c0016fc0408100412000e0a0c140400c088040078080000060c702002041c1034740c19bedeef377badcee36fb6daed361afd76b759abd56a751a7d369749a3d1687419fcf677399bcd6673197cb6572993c9647218fc7637198bc56271187c36170983c0e02ff7ebedf2f77abcde2ef75ba5cee370b7dbadb6bb55a6d167b3592c762b0d82bb5cadd6ab358abd5aab54a9d46a14fa7536994ba55269147a35168943a1506813f9f4f6793b9d4e671379b4d66933994c6612f974b6592b954a6512
  | 37=>0x28002c543028447c7000040400083e3c0c3a5508040c300418361c2888001168446032d5a83400000134640c00dc10040174701020682e15ac08dd0c2a3c0026a40c98540822001800481e8ce41a16101200004c24100e2c0b4cd49406d81c0214081c6e00250068000428a80004102034b0306a000000660424625e5afc0860045608445201687c081c004e280c100015e44a281400703c54341c08465c43443e3004103a14243633d1f42e3c2a3c0cc42622001e8400145814c15c1a169c7804801210000e0b681d68746cd8744408d0443c00b8a4986c14071c4400020808c40cfcb400660800283cb5300038624c080440085e5a000800840ce40001c06c10ec2c08c0052c7ca40de8106056241c52fc4e000408044a00464c7c1400423e4410242c3a2000086c44143004009c362c3268101c2e29b0045490c82a0c7c40001826000009c010351400221e041a00163800043430120e381414100a06546402a4103a1401b034ec36200408082c1448c0327c1400082e2a01d0280401d80c26780014142070ec00581068e800843ccc00842810226404202c240000013c001e34001a00ac012804cc78164c2012740e0a549408100c0006280458ddd0340800304c9c2434022c0060040c383854a411383c54b008384c006c38005000c4047404907a9c6c1035a800485876047214c404dc045404000c10003c6e7c10246a67941862440008040404982c30045e2cf40c5a0c56c400005218044e3804184a044c3c0846420c4010b4a024080c24343e003a003628000c14322e100000102a002622d920001e001a1612040e080c382c80040420001c0a505c06e0000210343c00084a0046a038242c042514103c200042342c0c240008a00004e8a4084c3e001004900000401c3a082434d4360404c43278b83c382e1c05442a0000809d382464260820222c01641e1435ac00181a16120025246c0c0c0e18a81818701cf0181c0a5c1c00298420060c606010001820012410709990040c08044004022c30049030e43e003a36800008b4004050320000003c0414000de40004646820840c88186c2c00182f0020b8600409041008042c08002a14261800b49490221e0cd40c1a1028205c001428168400123c0000106868001c00201084087800740e5000100404000acd98407ca40de0102840100c14bc20a06c599c083006f81c2c0008d002483c081c4e00003c4a46902042141058201490d4cc30cc554418f43418041574382c8900056c055418000800103c2451bc342c081c3c3f2cec18743a4d30480036a0640c0832005c540400102e2a2674231c08780c0c1e181a1608000014c81428120e040004200ac05400088001a960140400149c040628023c1400c09cb0188444002420155c042c6e6a1020200485885008918c66141c440004186200
  | 38=>0x560c532c4e184a587c0846423e3a361832142e008c2a010426005c1822341e14048c0000e0881c1bc9bd0014b8000460045ce4164004044d150c00307d400000ece4b0801de0000008042c1200443038680e7c28000184a5400a106c060101080002006a4066906240f8ccf804a45e5a4857580852946c2804094179edd9d0bc00100800484e4a64a0476c047c42103e3a000036322014940c2e741cd8182a2600386c040805a02219d401914804bc1f9018043c1a161c30b4182c1d44bd98b89c1204e00e0400240188500a017c00209800340000060c6c0c70047494386c84b8021404668c144463045e5a980c5c0804087857f05214004c4e080008a418804c4a00bc9440303cfc1014704642180cec0030c40c743e003a8c003c18081836e574043430841404081832142e28282a00780818c0089814c827e0225010241e1a00240016802c1020001390402c0e0a0660c401086448005000d8023d1040703804008a7486013082787e60180440487a7600342020726e6a00666220000c5e005a563452344e4b88465084f401101cb114c8423e104c3a5c081c0428d4085036108c01843200714c2e2aac300c1009443000260000b022241e4420041a047c1c04b1704c16340050a43c1412300ee80c0a00e4094406c80d1c5814ec703c040210446e6a01a828666200e87455385e6c005a0000b8001000105601cc524e0028084b3c0059d804481004984601d000353c0042003fb020e870043a005c36327c7408000400cc1c2e2a2608cc000138145420100014220cdcb4045924041e88001a080030b00416120e14080068dc00340178000b58a040002c0600259c30029cd8147a771c08240cc40410a8940028051c2c720c003c18a8fc6e000c6a6663fc5e105a10565874f4705204ac4e4b4047e40400080c10290c2db800423e0058783a0015102110046468a048880084380c00360008101c34322f142be84c0858002600c838400808223db5dc001e0c10100025b82c1ad41613e00e0a0c060201a48c08400034146ac1d04cd4660c00006214303078ac504408f8085f2c1408788c089814009855545a384c9ce457205230203904042c003c4e444a9c1918286446184200003e20643c3a041c103788320480902e2a189014268400840898221c1e00101a161810000c042412005c0e0a06000808055430001490a80010440002745514560052006ce4002c4e1c1834244a08046000a846800c1042008040003e3a406001980c0160007c001c14083632006420009c2e18402b4805702c542660100000200c2c6c9c2c5558bc300424144064b0220101d00c1ec41a0514243c70164068d8293c006012040e000a28540030001000000600d00402209c00d0902500a408183414000164181838001040b408bc58524e4a414c4670000100000042
  | 39=>0x9a9693988e988a8682c0007e7ac477c0088872086e000d2c6a286730620c00045e6c5a0005c408560852004e4a7c004624a000423e203a0437d8322e00d0140800042a342622001e089804b400001a3400160004120e480c080aa004071ca403fc0000ae0024aa94b5e4a6c01c04a3b050209ecc609a96006cb893348e8a00bc86d0827e0028a07a8d6028a07660d02428401834001c726eb0281400106a30106d449466625ed0345a575000c41000524e7028004a78e03446a80c5df0423e18103a6cbc3730326c8978002e2a265920004c0822441e1a0016120e0a060003c0640000aec4aac4a63004a8a29e9a969c10a845e1203092fc8e8a868200001004007f100825247a10761c583872fc6e6a0081b83c1c6600620cc800845e5a98040111e408108c5653347090c44864004e4a46421c003804b03e3a0478b0360488fc003220082e4d682a26000008221e1a000016006c121c00000000240e0a18060200ba0000b79c3c758cccb2af3caaa6a2289e0c9a96920421ac403818081c248e8aa886833404507e7a7604000c545872386e6a6662880000005e5be52856524e4a0400245446386cb40c01d81800423e3a3608bc74241444322f1000302a26220c081f459c19a0080000b000701a140020161211f80eb800b87000000a060002186c08540496d40c60200400e093148f9c18940808148b7086008228007e7a8008001c4c41080c0404040c147621fcb0723c6e08106a66ed98600462304c805f9c585a4c485653a44eadac4a4642ac3e1c50009c3a36326c002e2a04486804009008043c0026c0225c005c94e8681020041e440010041a160c12100e000a06032454aa009ca64ce4200084200008a29e9a0470968000928f28341cac0c64012c948a0004685cf0ad9d0c86e4827c7e7a7876726e6a00666250005e5af8505600305204004e28044a403c04013c040046cc5842243e001c303a363200042e2a540024140c7c24261c22a9502410001fbc0034081a1608120e0a08841c34011406023cac103444960038246804089200248e088a00040001fc008608809458820c7e34307a100000ac1800207628100000728400edac6f1404cccc009d3c0c285c6bac6662005e5a00003018043856524e4a004618420010084464003c58003e000c3a3632c4ac2e2dac54096c2a14042674221e1a16782400120e0a06b8033c880474241415a462105ed929245b5c38568c1053a1cdbc00440800449c10f44e0c4a46422c1d6924203e6834dc3a36b484a4146c70b4702000329064500c003058583800142e2a480418682718083c002c244c22a830040c1e441a281c08040110b41600120e082464000a4cd00740340040027c4c40b01451340005103cf40c6400007a05b89c76722c6ed86a661c0c94703870b10040625e1004005a001404
  | 40=>0xe86051d00c5a0130846958370b0b8b2c3b514456b8dcc33781104491361417414075f3d0a0e8e9bc254402498b505a2c882477db1acb4344674d3530a6330cfbe917a772e4ecafb79fa55071c3b208129d8ab7e1ab378ccb34040304654227e89653b2060a034e052b6026233bbcb28d4515f465744dd61f605ea762b3bbc838da86b0deecfceea0031770ca16a8e9aab8d2fe21648fce4355c17dd8b75e1c5c2815583a527ee6bbc2e06d347623d557a0705477888c118175015178794c57b6ad1d6450fad873e0d074230425662638462a6b8cfcba2d0122b3ceb3e82ef55066c9fdcfb295b50dd19264f2ae23f8625781e251caab3880421887eb3a06942854b5cd9f502c16003f13adc61e81a7a49d3ec7d631058922a2af3b5cda0dadfac201405af84174205d6644aab68113f79b8985d9a1533104666763e4a87f9c3927134577e5c192a30d257139106ce7e47523635e2b44babe432a9205786c41f5f5dded2e649e2426882c05aba67091f93c271cd999a3085b8ab543a5c46c874ff1e3392698c516b2a04e8929091de380608ae13c2283705908c0dc1000d0007e7a107672fc6ed86a66620000005e04205b2856536c4e4a0000470c423e3a3658640832882e042a26ec206401c004221e1a500814288c16120010100e0be006021c01e8c6c248be002cba00b6b2b8af9400aaa69460ac9df454a22c0050e028189e009a96100c93988e8a864c2019145014827e7aa9d41c247719a47204dc6c00e86e6a66640462005e40341c5a18005652304e1d506c0050004ab44628ac42203e54b43a363244602e3db8402a21a42622001e301a0d7c34160004120e0a24060200beba00b6b248693810ae48bd3404dcaaa6a29e0058289a9608923c048f3cc014008a868298e4cc78007e147b58501404100476007872006e485c6a66625e080d50005a180010562040524f004a3514007148461c084200143e3a370032002e2a2658224c1e1a160c981294000405580e00000a8c09180d40ad6ccd50061c039c00ceca04c64400c2002cbefc00bab61cb2ae0168aa044ca6a29ebc9a1424180c96002c04d02c929ca00009a81c048e388b106c860970833800653c7e107c0400087a2076726e006adc3c384d7466623d1c5e5a5652044e0534004a47a042610c083e0c04486c54f0003a103714322e582a26221e1a1c1608120ffc0a0806e40224000c9e4c742c9a9692f4188400980401c8248e0c200c8a868210fc7e48447a5c107600007201f46e6a01a06611a8006c90889c6231585e60105a041456524e4a461c2cf042003f603a36f408809c323800702f242a15582724005008d8c422a41e1a8804160c0412000e14600aec618418060298bc48f020588d48a40c0004c68801940045b8c200bebab600b2ae18240caa00b0e01ca600a209041c9e
  | 41=>0x51cf405210148040d3f0111811488a0128088a7170fb82640d3c4e55eb01240822cb0bac8158971814e4aa834b844caf80778db957d8206051039209f5476f27953ca6a03d208924c606593a661c23c273fa09204208f8138811873356bae8d01662fe81b00a705a806d81b013601173b80116c01010e8b7161e1180192062a6a00d2016a84501961bf0c574634ee007e013ba1fc9aec231a7606104b406938ae2f0d5a007881c40700ce404b49a408c01960610147317c3d40f681e60431f060510176046139210361741073ebba8aaa7579081f40a20a1e208a91e13d93280c5811a05d81e172f030409f866a0c6046cf514eae16a02fa04701f2055055a72a01c4cd50234045bbc20c60138ef88132075037a0b59c6ead3c1b60dc01d1113868aa333024062815a797b6e2065872639892e6040235d2ff3ac40f71b280ecbda38a4b7034b781320fb82be8cbc0d80758df00f2c23609c01740e402a6b5d5c480ca060b236851f7b201a4095278e2b5010f79553261afbe8485882457638142042028b292cc9e04028524f601d826403fb7a5012ba7f8118285017a044dc1ed30c89a074e8300708135a6750fa04801720b7a069656b633087016b45654880f51f38052ce22053db64bc4684c07c0102e4c0136113b90aa89a81b88b024209c3f9204ddd5362301cc04e3312c6424974b8d2320db8237424acc810f0105303816839481c80ca3bac0e348c26964bbd018049c097bc7e30d6822046b90a4ef0e6a86c0755239a01804e03ec0524eb205219fe0758274c81815f901d8047b5b6f4f4b9c649cf81655cc664c6e38120864011991ebf74044895d76bdbb6d5d3a9804125b913966bedfb813ef01815204749be05501ac0bd1cff161027d05d9a5728281aa785c9f604a012b1d1c0f28a1535296987f765a9d7c1589392275b28485c95401c10218f70a92807997f4c62824417bd64c43647cc073ceb00458119566014a45325fe11b8f150d8dab031e825c073baac7f9e0997c20a6edc6c8d78fe2274061ca1e0fd011868aa44405291e4dad8f24130012d3176a531da02c2b93017c0400fd2e8d01159ba9acc71dc87a3565d515dda188e5867f325897f007d6705381e91019045351d1ab900aaba9c05ea9e80b11f279099a6a49ade24ddc53d19d5c0ac05c902c22e8652124432ec3205e2351889384f6276dd4016113d503004009366208e965de85864c6d7850763a4272261497d018b0a09b608c45b02c4d1b50b1f6b74a0413bcd82f570069416f407bc498a15815404253d923181344fb37587cc0acd3d61de06273dfc0408172f4c81354870ace514360841746ce05a3e2207540d8b0c162e94e21e4bb10158b40becebbaa1b746ad728085ea088b6812286ec204bb993cadbf10f12da99273dd60303268134e11bc7d60401279920
  | 42=>0x1094d2ea1f3306c23581668f9819a200011617c81fe082827a28e868412487e407b0e90cb2040ea1d86963b6011c1b1afce0b7c6740bf5e291c12a0b3f8018f62d01a74cb010007f02ccee199d804e046c65dd65d45bb6a6e595e7c1fd01b208e04180fb833e059107406c823837101d604b0a5a088015b0eed20e12a01de50c83c8094086ef5005c611b9b1c25bb02a072b5431c3676605a8ccd4ea027004b017805ba5918e964f01ac515405f8b185713d18270026809682fe1a988ad4cf01204533b8e1bf023005005e02bc0190a44813a29e98c4266cbf4a5684ae0c5821c045815e05501c122edcd1605b04e087828e11b826211e82a608a1810493478388e84c6091027a2a1814147001e6d554dde06484520d764d32dd020b7e003d163282e2076828173561fe28001be16e86c81ad89d20b4077a050819470736b2fb3058a3de846e05101370d4013c07a073809d05000f6af9a069811054b0147a450111a37bc1806196100a501ca05787c44670104ed48e04b8001b809c8bc70eb1b6006a027c66c01160a588a8c1682280de48c3502817819b0aa610ad75604a81069019b768aa172e0ca84e00c581760750e65530458809b817a041011623581a60df023a051968a2e523dd1b4448a04dac2411a010209ae6940a4b814813bbe809a81b739c84f409c016005201ca102081c0f88164336650628484b6a5f01f0d1886fc04e010e08784aa
  | _=>0
def gbK7:Nat→Nat
  | 0=>0x955f1768e57ea5d55c329a6b5a3c729579eddde87bc16954d0f81ad5ab2d754ce0e0c3c8ba9b88eb88e99d5e4f11faa81cfc7b205c284aaf467f56073ed56fe87bb6cbee4cf9b79f30ed51817e9b40197237cd4dc6b274b12b4bb22b9ba9ea671eec5f9ecbda8ac2c5053e1144a7722eaa713cec953e660cb59d0f11eb8e09db33d5b425ac33c68092bdd598365d37269b4fb5b70ea67e6ad4e29a9ae06035aa0027c9124b7b6d874d941bb366e7293713ebb2d0f6e3269438a88305cc7084c07b609ac0bc72a2f844ff42c5ce9ed5056238e9d23b45ce2955758e9ef4cb62021b58ac8e6b5b722952f9cc5f3a82c8f516baa754e640038f02c55d1d82fb3f883e22949135ecf2f519a6347248c09c1094e43c08c5df0bafd135256c91d520d7e4f8e8b0f54c74f2fdd193f486adb8ece99992c9865b4f6b379274d6a43f2ead432e95dd1f8dd5f6136aadd2d30b75a6ba5a8cab187da2ef68f50b672c727a03b099d8237aa2250a381b9f28fcc33fdc1f1870d55957f6fa88ca429eb83e15a6dcafe5169566b0d52beedef72a43f1d77bb04d0e95feed30181020a622577929c72dbdf9b881122807d879fc2da90514869800de768b9c019df247a45ce249c0d09853f84a3ef243550fbd3551d5d24c304ec96237853c2cf935c6d3d40e6684d9d13576e875b2a917aa8465ec3cbb245ad37de16eb32ae5a2d2e64963c776dc557fac8ccd317d99c3831465e6053bfab5fa69dc90ff12468735450c7e1bd823550c48b3df44ee1f0de2cd648cd41913153dbb0ac70761947f1058a29784c36a567d369ec681897ac54aafb4c15b4228e9a0fc9d86a6c4bf0331996ee9ddf376be267f49ac7a8122c2ca80a62a987ca87109a154b9e3b14725fadac7cb15776b228bb16c4edc598c2cfdc6618900742db45058203c6cfa07cc506412b324bedee5041482f5b4c3e77a535507c3c4b22f055dcbeaa5d164874887ffbc479604ac128f00b97750e681256116cac76ce992820a8141115bb637b5047d38ccd769f1bc70aa01df254294338727ce22db9033c8225e19bea0de972f27c9bdf6b7bc84c119a3c42b678c664228cb3b54bb1ff4f0b87866e07a24c4fba1f1bd24dc756518fdb5fd5b22a781814ffec4d9d89833024479a55c5d9271a2f6c3135fa1be9a89e7048e4833f116e3af3c984b62e19afb2f50d2ce36bb38e9d9f32e3f1283dd49a3ec687c270664fa324269cd51b16bbdad876d1d9ebf657395786b4c4ba2b89e40d541d73f8831f6e796d02e120c3eb81e16b712cbde5057907cbefb2bea07956589dc92ade102f14e7476e6829e8fe5f89d2f468011bab54137231e0963832ce965ab1b4545e1ec0656b03d075d3ce17c51dabd5d86dda8f2d72fbb8ce47ee188e334c6320f6ee11dc1c5e1ae476ca7ce511e755f48ef0dcd5776fae5a283
  | 1=>0xf09993b484018062730010e6bcded38cfdb5f8060cf938736102334ed1e457c1daca410531745816465b57c03d5a2dc648e90124fcde60e445eb4c99d3df35f0e2f8aafd4729bd3d7be9a7dfe08299b6e471edb667041bf52837a8088477d572fb5f6ee6eb92a50d4e97edf521f4926e40e9232e7b92abbd3aa01d9c3455507bea64fce26f7d6efcca715c76e5212f4b6476208b999d2f5a0fd4d031b9efdc98baf1d2994e374547ae3e70c59f13bafd21216eea1ebcaad50cf6c0653f309bdc3118999ce7d057a250ea929ac163e5b64a50352d9d4c8a3ddae15beaf5a32e018096b6aca38740ed7af818583d8a5d74789072fb6ddd4d17106184713a74c24b88f9e7a7d7ea2a215523c09759e09baa7947c4b3c21b6816516488e890c2f639ab4b5217436049c34f9a9747ad091a47334be1d2df9001ecbd1aa063170a9c930b2cd73ef9664d6607eed716511497299ec7327f2e3fdd245cadbcd3cb91a40dcbdeb3533cc21f3b62509351a75d217beddc9bd2706c25c2c49e9b7c884255c02e509d5fa3a076624865d8a522b3fc6471670557a3ffb3637d325df888c2a8b6211bfece62ce493cf7f09f206832c5d1db371655da08bf107e318b838f9a5e80d8ec932df153bfa661be3ec499b4f368abaac808f93a038efed17b3e5a8895643c2bdfd94e4835a2ea3e09e7d39372f2f17feacf520140bb8b657a8682f470df963554dd6223066be2beba942b141c172d1b5734ede15bb90be582c08d7c85534015056f7602d2f2284557f18dc8a8eb5b66ba79adc852ba23466437d58b74193b5754f9411bc520dbdbfff85f75544278b9b119af9eb93eae993b621434f8b5fb32c03d5a337b724f6758cd72bbfd7e24514b945695575984dfa41709edf3ce709633a24832aeda46a330b291b653246916b1d4572992d42d421f41f15e642d277e60ab693d33d4c27b2fe7c1a22918f2595121fd59e1b925d7376c721c0ca7fa2cf95237dbb82a7aee8561b9072ee4b300dc7045fedb57f8629385dfe3dec80b8327a7d75631521f4ef8a880301e7323b256984482bc877e117fc5aa652bb701fab2933d2372ff60c0ca5ef05a576f89fbb6f4d0214363909d4060928ccc84e15c8bc23ed731db78b59b435d11d19b3ea81b4ec70284ec5729b232b03c62bc0657e1631d6b5757db54f806a17878f28b2ae99d7360dd8744dbb693cc721e988eb2b3adafc52a94533994e7fd53d060c9f8e0a2098a2cce65beefd54cbc18f6fc01f1dd29e8ffafdbe922903ae864fb43cfac560c78b94df3b803dcfda09002b75fc7c51a8585f255095c12f63e7999a253b811b9d1f3a1298cf3107c50e12c5d270f1ecbd581b4f79c695a4ca54698fc705ab096b81523bd31098214496a89b83756d5032ae9189e793484e2795722a5b33129656c4ab1a851847af918cc01
  | 2=>0xbc40a97fbe2e0b88a246c0748445f78b6a48b73b7b46813bed3ca1b64ac37bce21902f396c6a4de4df6bbc64507707e084387fb18b6ef8015448305d4cd02a347078ed60a0de688d80e985ff4e5be7f11f5289f3eef5286be30d9941bf51ef4d6358a85af7a77f49de26e783521914127d399473debed554e22398a12bc83ec2cd044068997d182b5deebb431974159caec9c660155508b7b2c4349fc13dc215108fec053971868868157fd41c2855f46ca39e3a4fd873e35162d4e34e8c9a386c46343e2881db823f6f56ff405592ffeb5ab5036e36797cad5f32abbbfe0df70a6471dafacc29af68cfd0fb1e76bd57b3ed9bf4bdb221214480bb9b1c5ebc122c357fb68421bf1917150b068ed06efcc6d43d0ba3aeb406f0299b0ece57fda96ca2843d6dcdc0575fb536776fc0f1f72699e16beeb290c287b58212d5d6728a10ad932b92119198e49730f632564b18a57fd42328cff3b7bd3a300263804f0b2af79d54201ea4b8e2ac93db71a78f86f471b62cbb0323f379bc22c196ba1a3a851e2adaefd269732b175852148b1ad2fff0bf357e42f38cff108fe04cbbd5f5af6924b8a2c1854fbf4f10f6fe99babefa3bc9be8e09f2800f4286f063c75858ee726c44fb5657bb3d0b1ae268ea9389ae6111a7230e45451be3927a32fd244ac1259a9a884bdb8e76087081572922797c78dd97e35730d817fd66f05773639f00c4308f91fb0cc5a69ae46c8796a7e444250f0ecafd5b0993f7560b1545e9a6152a1af68227f6c195a74471c77b384f031762c1775e7086a74a355018240c8d1123a83ef0701f06d52db774f53d693b8ca2ee7092cb0afb694b6f213d2f9ecc146c08bab810ce41b53e02107140ca0c8887dfe2cd911c64cb977543d0d35a95b29112e962923ef89ba4d5d998ee8f9a248402901b2e65d26b3262020a2a2757e931bf50e40eaf097392df1d2d04e11d789ed5204c61ff55e62777481bb52a15ba68b853ca4798a28e653c4bf0f43a5c84ac77552e0cbdb0fef93ef91e3995bf5a91b35f385ba13e832283492698570226509f7f3436b9f979670b8787781d1494055309d0dc0b6400a55721373e39a63e8fed50e7ba07a4fbc71b0bfb0812452ed3964ac18f6c5d4e565127be0413198d8c1368d5466721d0c4dc5626dbf1e35a567f54f12fa748b14494e818037d4fba8e1c3e8bce2f4f21650fd2a0d079b97149d9d3fba2877b53ee0ed63178a3d5c886a24ceb333f02ec2c4f33540c9e950d6ad15675db837544e06e52cb40b259b979d3649ffbad3b6205af36e68419189f109f5e44527c0ef5593d59c6d91d1d8b1a20ee2734db209e8d7164b1a14c58a74d18eb4f06812d0126fbe2706367c2bf57f56c72e209d02f85c54293430d16fbe5b1bb1571be1f80973e0a553aaf2e47f1e56239893b0d94afab6e3afe1085
  | 3=>0xd4e26a3deb2729ec32fa7a44da713a8d30b2ecbee48461cd3dbd725f2cb57ecf19c1b4056bc8f9ddba364e1f739754bebe99842960a71c45eaf09d63c1d4c42ace336392bcbe2be9cd80643d70bccaed88d17c32bd3a052fb5e3406feedd3b8702821d98c35fd7c84dbfe39667ef0c11566f295f987788f80178ad4a0eccac80c5af95db66dc0fcd68b693e74a636b346b06887470d4594f5f332cfc6b27ef446c366d53752a46408feafe6a60d65370d22787d029712e587fb2ff604d86932d3837dc3822f01b53d382a552eb48b4f351f7978818b9e54b368041e0b6a96ccc99dfbd422930d566983c9c68293de37ab4f0c18b589df29e86332006893b0263d8ddf13c5409fc3c2fbcab52ec211028098723fd2bc05874345fb972d52152d19f721464f907bbd223ba2723fd47b3c50f10a7fb498427de6e72ea37eaf59bf8b767421217bb45f5b0f5a3328b209969366787cabe54020acc1e015261b039c70353f202866ce07d206b0028b2548caa938ed75aee0f5752842285927033aabeee4bd3937606217027fb721834b86a6a139649483a265f17a21bf0f7bebace479eb5ebaf0b15de6126716ceac7b633c51bb1843f462449f8ce474ca225b346276f15fdaac8ad06ce54c22da43b8387f130431c1310097808a8d62b68a0a5022a90c8e5167b1776d4e041e98975f08c5eb7923bd26a1b86f760158ef6e3e876ee6d0f80f74a3e85f8ab2d2d66cd7ecfa78e6b4de45efa7e0f4c43c05a70b96d6677812f546cdb7b7a4feefa5fded220b7dcc09ee5dec81e00f74af2ad74f522e4884ea1858d4d9fdf5b59610e46aea2ccf35a2baecabb99772f674b75743b3cedd48687d1d9e53f1178ceb6156b781831494b874776bd04c937021c5442c496bcf25d4c7bbba9df32f2bd4c04a1a4b8c18bc024ce1b6a13a23feb7e0d7c2d510a87055d91fb928f04dd72fcbb6bda7cb5134f0519ffcfb7379310cdc19ad57d7c84803298806d9a6ef030a77dddee6af56301c1377795e242023c78b1ef066357d71ec106f886e70748f8beb067569d938e0e52cd1e5a5a24c12c3b1ef775dd323f4888112399ae66d85dd2699e730f6ec7f3e19eb2320a35ce61392ddeb01bdef5da9ecfa9174d4b1c3e1f351fc33069f9aaa6c08a66d35c0570a16756ef5f77c6b8623deaab5631a5d6e24be836ef58cd194598e03540c45204a014fbebff32dc72d0ed4c5219abee7f4b4ff6aa0efb00ca08afaf1327621896b5fb7aa52db741371a120c4c193c776d06d72fbe77d78de3ed8ece157454d631e608d04cb615cbb6db78a74d2cb888bbb403811a60073ae07f7cb08bd0ab34a5e65533839456d221c450a1cdb3ed178c37188b6d9ae9dbe4ea6699e1527130aac4d82530a93b8f87da245716ebba3cbf07df34152f138a06116bcb435f63014f903e9d1714d9
  | 4=>0x545542045bbefd9d586338d9865bdf404e43835838f40d61fb59aa5b5cbe800661fec94de45fce8b7abf4cbbdb5840dc067d3e7a2473ef48830756197e0946c19689ac7e0ba7ef19d7973ccaa56f095aaf8c7c5084a7c9243a82eab11692134ef953fd762ba51485bc406ed0bc61ba744b3d9d8b8f07ae82befdc217639872a2fdd4e0a57715af496fc35aad6cb7926f0f37d66ab0f4304c7b4822fb9f4653201d61620d04d2e7e65896173571c4f2c1e7cba328c7834ef85f5dafcf79f40526b6df669bcc031b9c56602ae77ad571c60a64a81c384f0c39c12ee15443b9c6c6947bcfb8617daf7e20079af9142fad7b0e41eab2c316cdec782d89a6f89c137f110a58e6df1670bcd0132ffab23ff29f83f908d47b18b7513d395da03e19e2b1cfc992eb069366e6daabb12a7c142ed374d292c0f3853c3f79aa47f58dbfbbb1d9e5a68c3e934395707d28b2e105f2c3a67840aa1c6be4f33a38d05ea1467dd2617e533ea5206f3d0f5be2c3c3bccc7b83409472a6162d5077be61c030297709a6554bf23939134fb338565bc59c2dc80bafafc296247fac905af34f8ae8a483c4146d4cc0991b1ad67bfc5440c585ed2bb4ed3ad3b47517d3f5c26dd69c24f16215b303f0a75dbccc5c416f3a931ebca331c35a03043dd6c1bb1a7a9c9d687be223efc5d1b33d6aefc113b9160d82337b6c5dfffa6d40c79e296eaa01ffe97b6c1175b7b2c25d2bdfdec0a9dd274e35ef060ad019a430613bb0c6d08577f297bd29194e77ceaa8d089e7a07330e040795e83d74c80155ae9b437a93fba9627af9e1492d079cbd04a30ce2ed3389f011baecfbea614cc3142921fbf2e943b374aec9c3761f7d91d4d03ce577bdec57716f4d6dba662c6197288849adece7977616f0425999295970fa226fbd20833414149a38cfd09bbd452e875c4916ca7eae89153e398b20473e732f43b018fd5629807e955b50181666296a64e42b7121dc3edcc7143bb2a68398236a15dd70b30cbd6fd1eeedc55ec8ae26247b3551061e2988b85c448986efac02cf7a88a66d9457fa69e4aff170c53d364b42bcdb64178009b01e3cb06f3c621672e767648a98025171c6631cc1082e442c8c9a60b757c34b7ecdbeab55a31d114cf1b9251159d4635ee9bd940628b6525b301cf3ecd2f0af9648b4476844d4c38fa06cc33a3303fd1683710c8414ea9f57c77a4dd3d0acadf7c5261197a5e4f79011f403c529663eef3a220b6161789ae52cf5050211b5241bd3935c1beba011675b029bfbb3df43bffe9a6bf2bc99d398d9ffa989967319255b9c1fc51cb2027d241ae172304886941990598f8d65d5c9815ad8b238141ef3005148e6f0141a77e50889576be6d17f55d263a457a5e7200258d021dc57227a4dae56748bbf6e48bd2332182727bdb065a4558fa81f72a30fe15d8294
  | 5=>0xe09536d8a96e46da0dbf90fa535fb928eeeea35d8ed670a326fabe85f671cbbb0e741c551a1699ebb8ece4744ac0335ca9b9f8baba00d59a8f4a3cebe119bcabe0e23a6f8b547c1c89c3e774ee47d81a9356297febfce3740151663265836a26819f25834e51e2c3cb6e0abf693ee8d34d718b92305bd0adc1667f8812548d12b472aba5999646def2009765a144414ce88c7bd441bfd98311ea47a49dbb09f16e3fcb44191cdddffbf0e300b52e1d35046aca215e4e8d6549dc7517e4741b45ff5e6289ead1acf3d0bde3e0ca38446b4d4b57ae0e5d094214a0f25586ba9b7d198fbab0f5f3377b73128016baa4589899ee828abef981b6fd4f3bf6c61d1d9bf682cf965cefb42b2b7a1bc534f5de6c04a7a01c755b09c805563d6b25f8332e307b9ce843bdf9769ed2c51f4ebc59b66d817c736858ab38832f39d796a25ba386cca888944c6f6ce88bd6760213a521cfd799ca3757b748903d56b10aa283d38d044edbb298c8098a8db7a35feb251d3339885c4b76af5d33cfe53d6bd23c3d52bd30ddc1a4930a494b738022afcdf93b9dae110612c41bd16b53eb22db49c762baf2617443689ade51fb591d7c6d6d7194f2966104d1826042ce1e0daea36bcd7010328c293e63c1771a8b631713795837625616b0367fc73d1f212057cb2f12f1336cb7c8e730f7ce45de89ea7e7d9328f5412760ce67601fbf5b6b114f801959afda393116fa135a052206a88b13b1973caf4db1e6a0837ffaa629c7e0d6a78b2ae7e1210c7e689c69cdcb004c7d9f037181c8da039f5b006586714744996d42f4a7171a39ad27a7e3e86708b95b74c7858753ab9bfa8dc7848440efb36fdcbdf8ea3fb312dac982fde9dbb48918850a801325ee6ff35b37c81e0d97bf7a37c72d59ac89af6f8911bd25dd5dde1178660d960f497aa6d2bfbc6b9f2a5802e688b6e0ea4eb586b99ccb81871457e7fdfeebd275d67ff1f1a75e337630684db200d40478bbfc9c1f0d2aa875662b11dcc464972d2323e5a807cfea314dcb69743269f3a1f306a1cf7c26c60f7deaaa0e8b03bf45ec7d32c112497c9f471c6d9446dede1910686a26c51fde5bf2b77bd50693770c6cee27e6e1e938556d256eb4a8bcdcb835502756a15d710b17467089e53e49e158751170a27d50175b50d6da46be548393ba55f7cfb1dc1742174d5cafd05c3f70db587689c4dee8de7968d752720b5a8aa4993bb5bbb8c8536f0cf3d4558e70f3760736d66f4ade3e8975936057060652029365eed495bd9ef5188a38cf319b2eb5e62c24cc0d42e8a83b638237cc3c4b1779cbd25095bf17505eb90a7d8ad4cb50dc2013153cc0500822170061f1b6d3e91e27193e184a74e44a72504d1b89df40ceb675194a10a0df26b9526f8f8383a733008546e33c7aab520b7d1561febbe663701b1e54fe191a1b
  | 6=>0xabe7f137d82f50d5eb784081aba818424ef00c840f373958aeb9b3c0e6aa4fbc14b7f7e88eb8ecf9d2d67ce020247ebf78769ac04d2ea4b1a3a495d3a2e246784707dbe7324a240a9d759f5aeb5656638a5c46417a5a2aff0f84380bccaf5843e2e8aeca40bf9e4a38bcc890f732f26a6bf8f051d54a6241a3bbe591f85c62315d1b9ba6ef912206d1b56ab2a90f9cafc0b44979bce18899d15438f6bc643e926b9ba54a9604a92a670fd7a90d9bb2cd02def11f78c100367d70352f0a2646dbac404eb8da2f8e798ec042dce3bfc7be2c414e2a0b55eac327c8e8a4fbd4305b5a1dd4317caabdeec1b49496d03193e2c39ed0562e155be2065f94f403f2f7cf71e3f556b52ec171d46d5f10d6ff81a49a4331e6973f8868dfd1e6e948d14fcb8d0e6d74344e4be4ffea9f4600a44745466c43be52d77123512854703da9bd9daf5e6cb2e9df9afb47cf4e68654117150f585da3cf8172dd7c36f9f1ed0b06e3126ce58e0da6b50bc4989e6c662158ff6de0018a7d9547b618945250b84c871dca58d1286441856844d48449e9c49689297a1202c6de92fc7bbf5c846d140f3694aaddae4757371dadc12442dafbb88feb6cd096ba302b140acd7f56b77d8343fc731bf3bc803c4c71a515df56975c0149396ec2a932c67b0a5162380bc6495f73c0c00649ea5df2194ced6fa5cef4a41c8913554749d79d0836f6e7906d6cfcee6cb555730308544e5d22038d5cfc25211461241ea9edcd77ed2ebe4feeac7e9040653800740b5c3b1ef80c0d4939ab61786eba27d3da5bd86f7eeb8d6973588410886348ad485d5e0cf7dd1daccdf3b038219ee66922e0c5c471eafc3e2f1b75b515a32ec669f11b1ca208b5b3a0088d33ddb44398a681a564b869b1c8640998504e523ed53527274d45d43effb846edb7a4fc54800834a4c988b9113e2cb587e6df2a54b6c6222bcf058f3cac1026245e634ec8d48bbe7b0e5b9cd39bc9d814a398d85afcf2f7143de1634b2e1bc5edd2cafdba2d744fbac3b0fcd0f3b1b8c42e0e9cd051d5c0f6bb311c769320d4bc8f90d0af0afa20ca4da26d1cb6ae30479e28ddf2cfec71e8bf52bbabd7c6b8cad7cd91bea50ae13db3b195d2ab1fce5255cfe54a14482c90fa13100ab277d16b148671b079264eb35899f5361120f7b04e3bdd9e84316992c552806e69dbb1107f4c1a9a8b92f9941d2815a8ccad7e40fc0416515a5d419dc3bd0aa7872e2f7ef7ab78f95b074150fa39e5dd2cff003fd45dfaf52ae485da9cb61d8a8138c0090623fa4c5f30f0821ef59fd9b716eed303bca154f149b49360666273d0aa2b0e36007a16c368a509a08bb45b2dd5c217520a39f85a90ec74cabfbf849d267e0a61a19e06c99fe788ede1b46f5d606a20af804c3d95599e24e60c4d4336c11c422c32c52e806deac90cbf2dfe12e65e
  | 7=>0xb08620a5e48fd197d6e2f0d3b37d349e3fe14a6ec587526fba50ec2a546eb9f27ae62ae1558a04370e8c25c2f74a53ab7f0cdb309a3bfb0a2b685ab40f39fd477ba8c420ebfbe1689b18570dc3803c4f7facc88f9a9918e1e8d794b6dc2fe29cb35bc6b667e2e60b058d7d53bf3262056d35dc4db38257f3cc364f5b4daa97c1c08d1f3d9e2dc1bd3a1cb911afe0c22edc27d332ba661c2aa927080fec8d0b79b246543cd580418c7a31b2a2b3dfc0ba2ecff4d5538d89b99450222d6baf5810bc8c1fc6fc4fae33bbd66c68311c31f5e4f841b460c3b2c8bb1c88b805fa45bde1628d5999e72abb15ec45ef70761f68f06287f2511111d17887fcee0381a4428e85b0b99428b8ceee6d2f30493d10fe33d63696f13a0be4b0436a241af90bd3bdc08c4110d5bb4d6d12288c42c1a7ae8b19e3143806df7b8a9f93b7fbbf80478e2ce50ce4c832bcc9b8d70417c2224ddd1937ab9b8b92cfd994a9e2839c80cc968d25e453fb92ec8a3086628c64c3e8d5b3c4c8d17958b1acc782b74c3733310f64083fe046ea832e9fc1449c34ff77f8c8eeeb5034b702b197d4b27b141da0643dc5fc5f8fd8b5e49121f1f2fca36101ac41bf14ef4086dc60b858fe1435442d34f93c9caca42a8b479ed257d7ce40877ef75abeccb9d848a1673d1cff2ad1425c76bc6b06ea7d55b22c8d9ba5d435acd708e620d3439ee61a0a36ffa84d8ffcc5223f5e3a78121270ca0bd89e177847cc383412b72c5e62bd25323f9066af5d3051ade1a1bfae01df206376f91420f8cc032918260aead343655faa14f6ec819e15a6a75301560089cbafbef4c6c3afd63c4696a55a92a1dcc2b4c99bd63d10c077e7fbbd79682e29fd9d9d7267cc497643e0bbeb2ae2ba01da01681ee21123d6907bfa47b473931ae5b092a1893ab63121d1b0c4ef4833b7901cc1c328410004c2d8d63953ef86af86cdb6c4742cedd99a7338f54d6e2a65eb13be1115eaf4003d6ec41bf3061e6f8967296501716a1ce447d5e45dc8b481e415fca02779df534771dde1b554b2d03736ed0fa1b6bb003cc7e3315979bbb9f928b87ecd71fbb8c22e7df03423f3f1e5fa3d2357ddcf392144adec252d42eb2e838a2f9e77d77db319fbb0708789dac62d829ddca403981f36485380648f043911c06321a79a1c26fea561126126339b4fc8379c69adbb775207a0b4b1a282b65b5980790151be3b464369a145f118e80bca474f2e9f5fd958cdd9713adee2ae3d86fb8bd7673e7f4424b9609efeae24f81b070a25f725b6f491d844e6741600e04fbd7996e774e189b8df3659986f1d8b7db019734510dde0b647c516d2aabd8155ae42ac3956085bacd1466f0bbaa4e6d0151eab415fd387a096aa284591a759c048c45e640102ede104b838b5eadc845ee3b592335b42f4d1ceec8013b0105d48d1b9a9
  | 8=>0x328613dc2a039ec5ff01cc4a52a678eeda9c0d5bc435c9be60dcc5b1bf292ccb074423d7186a80a5e4aea2b660ef99d96c6110f5892ad3b34da376bd9ae3726c12796ed00c5cf7262480e04c745c5b284bde5c8b7282761c9da54a016f4da3017824bde2713f921bf608c290b17e899817096f0c8349d7198a4ef935e35ff4d3042242fe928f9279d5f182ca07995b6742aff25bfbe0aaee0d206c085e6f8fbf130c7647032f0cbbd80d0862927a3e133b46c6745c6d761af55e804ff2c09c5adaa53457d74c7bd94a9e1f592e29b25a76ee8cde31871d4d9ba37309a1583761fde5a383db7958093d6bbef7c6511301ad7a1e5061fb393f0d9ae4570ed7c530c58d223790dcc6df8298067ebedff3d8586a75cf3137d2ce22e6677b48842588a2ee347aab4703dc282eec0564cba79fc730e75c68cf2befded30ce64d9a95bd21e2bd66cd945fce55d6e83ca23653b46b551300e97e2eae8c73782bea31fb91ae29f75f5af5218ef859a8382111e9e5a4fc00f5da7d42a0ff679604647e015ec50b16026fb5a712d4449008a28ec88fef73a28146181c257de83bbc15b9da4ab9083cc2217d837b9b2b095ba0f8ac3c820b9ce2eed7b172051e7c3ce937e7293fa11db356f49bc74d2973be4e232f493e4a0c6ae34fec8941d18bca73de931c05b9de7cf9c64948d82045c675d42348d1f86ab31dae2bf7cc66413623132158816f8b0e19ea803d3224e09ff889d136ee1123e4c5f43a8eeb4e5e5fd1ff63efe07a4a98ed1f5b45c287698fe35a6b1fc533b2b4cfecc28a83ed4714ca4c4bd46b4e9f131a0d7c61d8f0ce76e49320b7509bcfb391e818e1f0b5818808b37ed32f74114799c6d33645123dab009ddf5b7cdb6b952284b643491996b8fb03f936ef2a7ca5f2ddea1bf41f4e52775a32be31412ea8add96b3739dab14b3f09e2f077ccb7d99c6104076f789e3302ca711b81e3562901e27c3975878a50444499cb174da725b145d39b3c511c0310e16c05ab58a266ebc1109d393f7f85827917994d30794ce52dd5ad158894d3b7231b8fe1200a04a581cfd9670679004dec3bc88c8c351bfc2e0a0dc8f9fcbb3cb611cc2966a1247dd5c46d2cfa6c99bd43a810dd8f4684d236b27be126f089e1edc8e60e7151cf3ebaa08b44dd120c8797f94adb2d4492000cb80918b9a035d2cbf412386ed68d479c9559143c5a48ed7a7c4c5a795d64fd4ffaa690f18f7b1b5ef0087dde5b6d47f43f9555c065dc5fcf0a6c76ee34d539db84e201bca3c5b44c2c6b6f9479ac546e3ab27685d260a53717e008f1ae4a6d06890d1b5294423d8f172c52abd4bccd8f7fd466e59d2ec4f0def81ddbe0588d28b6502d7ca9f797e744a151a8d583bf1eae485043f23471c5e5ec6e08f7d264d9bf79e687fe6acc42987b8e07cd209f5e7ec7857233a42f006530
  | 9=>0xd866c655170128015c04c88fac2068b0020494041c6500a78a02000c0fa4650700082002110086081cc0b1f0074d992e18a1080900302054a132249e06083c7041a2c10238004b400085072c40e080a410040604032046968256111290930000749c32500091a1a47e51d681231b3210a172a71820278270c23707a41a2803200109041638009081c2300a0c0012818e80006cc8a2e68ab6260ac0e0402a1118001027c3c6981013406048053a00f858680010140424c0a0158200f94b2020ea82a0241018100101303064b9a3430415004c91022486520958a00003c68b0c2540a0e000360440f0c041452e00600000930003508812a70a9e081005000047801b44c0419845d70620548020119126084c710220120f1c4830d0008582000920812e920c0f281000420280000c700020024a04aaf1c08181170000a9300188a01f893061a1002c000880499585860178d0800246070409105d00c80c1800e30040000c2c2008e0028000101010a1c1801cb0505172054013304400f081850c24280027000f0004d90000c00112a43400b0068000444021c880170c1280380d416a2206c00d6145450040f020e0c00d130c78322c44410f7d80e0d171850e1200384f11081c34684080450504a4580560a1051000002004c00a03023a70a0000000000000000000000000000000001390739c5202a4f35a8871870bf8a25fc115babe929cb9b72539fff2bc453a77e96d2135892f2f1e98516cd38af6aa0ba69542e919ede62ff393f3b9d01bb9f429600fe5d369496b49b34df3b39fdb0929f91b33b7c808a25b9af70e692a0abfa5a8782f2023614171d2162e18fdf072d3cdb3bf42bd5df5024b98ad61e49389be28895b51a196af1cff29e98297b65c11ae6129f4877088a9cba60402ee661d2f313df66964b6602bac2b72d375106854794603681184f92fc1e26d77149b98f4963057d72639b8edd142c4a06d0cba0d99ca9070023672f49cf9831441b2981f3c31934baa1bbfebb2cc2ad7dd52eb510d8e183c734f14ed35c6780dfb37c73ed3c7ca54d87cd0e2efd3a2f5db60c33f8d8e8afb497b6835249cdcf40a0a578b7d8897c175079ce12065dbaddd33563e089e8830eede2db3f18f612e2539cd656900be13d288ba1f9fe2189dd5e6778bbbc0ec1a2976a36af6a73510792ebe28818c6d5fe00b18e8e91b6621cc7a49680198acf13326d55ed01d3081788c4d6e54daa959231d93219807857427f83c16c6f12b4b3046bdfd4bb0f0ab12b0f9c11b4e989f7f7f1d943c310dfa82ccfa4b5abc63d6f0a194f92f26ea4751efd42228b716ba51946ced2b7f4a987445f977109c6f2a89fdfb1052275a3b2b955e305002e235db0d33a95ac73558dfbfbc3559277b1f0fb6aa51dbfbc79e47d9fab795e71375c5b96f4c0d49a2b9643f0a88fa
  | 10=>0xb0d62e0b2cf072a1128548ba7dc15215c0ba4a25f75821759103280c893e2520fa0a20a02aede80b010ef380ddb5c18c1080ef466a5619f4bee581260aa0801e616012613408e4d23ca0cc1c01e637a3340fe57815c2520ca24d8c6484aea1ac4fc27ab70aba13e5852dc3fda1f0a816224608829e0ba0f82681d41340aef840ac3a01a41cee2c08f10635a08c35e08630012b406f6c2666d408342609a9f816d9fc10a13609c10094411b50e0e426e0e951d7d187e14623a09427036e0c40d40f00c80801c71ac30a2a617431d812082c9a13222031976f4147a04dee2209c0d65042ad3441600f009f1860800a888a0e609008e1e77d00833733920a20921961806cd5680fe1c0242133518a700d60dc11ae9e0ca316c530ed0c20a00c40cc56fa1f7a72f21492d80ea0b94a54553181afb68d292433996a60959ec08e22b8c20c245cf394ad02ec46de145678c0f071fa84c53b0a8de3d397b37463e37e0a975ed620840a80cb49ca0e1cafec0d40d851e0a41d31e00f108c39a4ce12692c0c6140456d4b796e9b39a1b3412c0d182c2b2f414758f6eea2c23c9e078faf60bd016094a52dc4b2bb60c894ff60a4c19f8606980d4e2868572be8b609f539a859cfa86093569dc8616f66fb015497459d8c84d1f0c4461705800a930045300603c68b121c00501e8a0302f000011a9ab8381000c68cd8885fd0708283168400ac0294e692ca0c8e918427c1463a6d8192e70ae0604dc116c987b6000868b00004870a0c0d266c578a1809680019158490a410024013b40496a224c8d0fe3e74100486c422325c3324001d154c4c21100c080f1a00589001c00506077000c9812b520053c0c60227001928ae88e72119e0f9dc028d8c32000172a00020264400f1a22400d0202164c005da08242000410385780c08688a40044e600004a8d310bc84f863a0001b0010c972a089e82260a0284d020a30780481e0806c1ab8402042d20950903850128100140c082000168818af3294f11280468444c3400034707ce8a00033043613e190080b80240320c2a00113044478d164090a121c10500f0180300008011d9e862001db93cdc93574cca7862997ad004812b520a527c895106888c621147ce9436310192e10a931c4400f1a2c4b20ec0505061a80156a53a5008c02100a01280108f823bcb60e3c60d992c5cc142a405082609800f5987340071000223f50d802ca021359c070a0cf22240402030951a0e884a00ec0001f3a6cc865c5c0082a09f3acd789862278042f9c078d683880004f010b00250000f41070440028300040003c4001e0400b8050000122a02b1a040b4131c46500244ad301ee820d0140589c41c40000802bc280c42cb980e72040831a020000008c1e2e25302100190a0014a462709712ec008f900427f602a40000248760405498
  | 11=>0xde0a20a04fe4d612447e11220a0f21b42c446e43808444e1aa1424455229ae128c3217e5e01d231217960210e14e08c081b1e1d504a384398409a320d219b1ff0b61f43d996a0a008a146b1b
  | _=>0
def gbK6:Nat→Nat
  | 0=>0xd5dbc6355586b3a3351b2b32e6d361bb86f54701d39395533e9367e24d5946913f6f63ff50f56db77690d16920b693716e5e0f8952f1261697e4df7236dcc5525ff580b16ba10ec00753c36358f6394196db78214d03993a6900451545516cc827616dc2051ae3539846daf8e979e4dd62bb29b533d0efc38694e7f985839bb3ad564698c56b1855388e479ad51a036a29b5ea055199b53ab46b1e95332bf40c6c88f4733a3e8bbbee7cb9dd9c480b5c7c856f8ba6ad7a3babe6fd62b70434a7d351064661bd690d0493a359c1551bc953aa65597469caa5f9b8656f1536e76fd653365d4b2f86bc14d3a153b0516f329369edce4df986fd535d46d36b39c8b70089efa04aad1a362fdd1d6a51bd56b7e0f721051a6231cbfc34746f72db86cceb699673c1ad27936b5e699e36f58be812349a5ab3bca45bee51bc85384d6d119f9999523fa4d21fd3a62692316b683e6bb6455b9ec1cdf1aadcb8ba52b6961a324b70973138361ef695ac5a7f2a3239d6381bb59e4d994df6615332b9501d3bc8153d606fb8a6fd70b8407512fdd4a80eb4d8d454d35d6a6d87f39bb65187c6858b41d29e97173ad34539e66f42fab5062124be6925514726bd756977d6d1e864c056f70f6f896667386d7905eb7753bf5361b2bb1234d888f7216fb8ca693936bd994d97cd7955512604fb776e26361869f5d24519726fcd356af7350f9674a9ad71b6d85c4c22f697d2d1243fa7513950d6d177f2383513a04d952eca086958de3af742a156a014fb1025103c69cd26376f6b711634e7fa1f16b76b4b6886f2496912e6b177fbc68490bd51bc956b0db77646fa5aaad85391366555b4f41d6acbfcb0433e61bbbd83ef35befcd2350246965669bd9539b8697b853865f50af534af696d5f701e6e6badd3a3dc344637e26fbccee8c3df82ca35473715b533e34d4c96f1fb6941d522f06141c510576b660622dc527185366c691c6ef05d53a246b69f6bcaa51c7ef1a4b47117693dd691b05db8369207e83006f3a05a683ef730513fbe67b75648363608df441c824bf2b404d2236f89adb8ee53952f75b7e9cf54b1644ba4b4c4dd691df6ca3f6b9abf53163bbdff14ae4f7434e9b86e6f53a858698fd51bca4c74c6bb9e534e7ad3a3f476a6c67b6b8bc6c0dd366da311b44d57dfb1ae5306469a5cee3a389d0051a14318e6f71443347c391c6e6106ee4e7b0b3b6ca556f768393b151a3269228534e1f788153c8e51830d44ce6918df576173d29ec6da695344f9c86b1d5df1eaf764d5c66c357546dd5b63d054f8604d117390c6ec7e6637bd3ad9c392dd6904f39d6f531ee511036b9fb6d1a3518d165b7f36d6a6591d5089ae8719e89abfb0116ba306f89d51626b318070b0dbb0ce4da62533fbef16e51606537ae6b6e649af665635abbe9fb9fa358d2630a1e8
  | 1=>0x1572fca36a9d54e9f5720822819b89d8e285932595f2e2353fa2b278a6521a7678e3785a0681d5800880e021be41900171606fe00660a32942602500220156008080e130420ac11a82e0f0218023e0424380d0b1a094a00280614fa16140700d20236460503010a021904173e22021504640e0420063c02200a0a13064018080050243802110062b872000408083c2210240216960454f0f48614863a720f2604560200100d0b1c0906004000122207080608e09e02008626221a040012000000000e081204ca16002c0518000326040228202a2e00020c00020006060600060c80018c002234421a1366930b4f20b53a064a5ff60cf5481e24957a3eb7865bd64dd7a394c466ca8698965a9ae695943957a3588e44cf451b596b1c46ea9c6fd305366a5307cd30ff4fc04e829d6ba6569b42396bae0001fb19051bfa6f662f8aa5f904855122d6b42699edd74d1f56593596751aef6baf669cb1f47cbdf7c36f89adc623392596db2a6d985f4628adbc053af74e771539ede65ff4c319d361f537d8ec6434dd5b491ddc19215357a425046b3c83a89ae72626998b5198b654e069261534e0315326962d518d06b0be6ab4a51ba2536f35310751241fb58b6577d73378517a2531215324bfb6da53671f18c053870537113558bdc21e6b9c66a6435113c36c9834344258f669a0db37bd389746532139323693425157cec50d73da35767651ae198c5efb8ae6a902df98ea088e3a4d5ce8d225b5836660692e06b243f9381b78a56b5794fa04b3a034b4194d688514dd5326c69aadfb263690e0d3b2a4557a463fbda517fbcf46f49cfb36149d0e4cab951c7f4303c651a8359266c9a0ec4a6736c3699fa69bca62d8c693c83862
  | _=>0
def gbK5:Nat→Nat
  | 0=>0x600151a022710c41891da719b411a987eecc48cafbb671a1854d1d8873d22b5d9554a0e9ec92601a9b4f4d7f68bdcf69a90d74cafa670533adf2934c53768ec0
  | _=>0
def gbM (k:Nat):Nat:=match k with
  | 12=>0
  | 11=>8
  | 10=>9
  | 9=>9
  | 8=>9
  | 7=>9
  | 6=>8
  | 5=>7
  | _=>0
def gbC (k i:Nat):Nat:=match k with
  | 12=>packedAt Su (i*0) 0
  | 11=>packedAt St (i*8) 8
  | 10=>(packedAt Ss ((i/16)*216) 216/11424^(i%16)) % 11424
  | 9=>(packedAt gbK9 ((i/16)*290) 290/278690^(i%16)) % 278690
  | 8=>(packedAt gbK8 ((i/16)*344) 344/2927695^(i%16)) % 2927695
  | 7=>(packedAt gbK7 ((i/16)*355) 355/4581024^(i%16)) % 4581024
  | 6=>packedAt gbK6 (i*20) 20
  | 5=>packedAt gbK5 (i*17) 17
  | _=>0
def gbB (k:Nat):Nat:=match k with
  | 12=>1
  | 11=>256
  | 10=>336
  | 9=>290
  | 8=>305
  | 7=>336
  | 6=>256
  | 5=>128
  | _=>1
def gbP (k i:Nat):Nat:=match k with
  | _=>i
def gbU (k i:Nat):Nat:=match k with
  | 9=>packedAt gbK9 (174000+i*9) 9
  | 8=>packedAt gbK8 (293432+i*9) 9
  | _=>i
def Sy:Nat→Nat→Nat
  | 0,_=>63
  | d+1,i =>
    let k:=12-(d+1)
    let v:=gbC k i
    let m:=gbB k
    SM 6 d k (Sy d (gbP k (v/m))) (gbU k (v%m))
def gbR (k i:Nat):Nat:=Sy (12-k) i
def gbN (k:Nat):Nat:=match k with
  | 12=>1
  | 11=>34
  | 10=>961
  | 9=>9599
  | 8=>13634
  | 7=>3514
  | 6=>568
  | 5=>26
  | _=>0
def gbI (k h:Nat):Nat:=match k with
  | 12=>2*((h/1+packedAt Su (0+(h % 1)*0) 0) % 1)
  | 11=>2*((h/20+packedAt St (272+(h % 20)*6) 6) % 34)
  | 10=>2*((h/324+packedAt Ss (13176+(h % 324)*10) 10) % 961)
  | 9=>2*((h/3202+Qw gbK9 176610 128 8 202226 10 202486 14 (h % 3202)) % 9599)
  | 8=>2*((h/4547+Qw gbK8 296177 128 8 332553 11 332949 14 (h % 4547)) % 13634)
  | 7=>2*((h/1174+Qw gbK7 78100 64 7 86318 9 86489 12 (h % 1174)) % 3514)
  | 6=>2*((h/196+Qw gbK6 11360 128 8 12928 5 12938 10 (h % 196)) % 568)
  | 5=>2*((h/14+packedAt gbK5 (442+(h % 14)*5) 5) % 26)
  | _=>0
def Sx:Nat→Bits
  | 0=>0xf803e07ff801f80ffff00ff01cfe7ff0fc47c7
  | 1=>0xffffff81fffffff003fffff0e31f8e3f1ff8ff
  | 2=>0xfffffffe0001ffffffffffff03e1f03fe07fff
  | 3=>0x3fffffffe000003fff00ffc01ffc1ff80f8
  | 4=>0x3fffffffffffffc00000ffffe0001ffff00
  | 5=>0xfffc0000000000000000000ffffffffe000000
  | _=>0
def Sv:Nat→Bits
  | 0=>0x5861e01658685886d4b18f900c6e36f07c43c3
  | 1=>0xaaa4a580ab2aaa90415496a061168e160dd85d
  | 2=>0x354a4aaa0081352b1a6b294702a1702ba02dae
  | 3=>0x183734d35cc0101938fc18bb401db41f680f0
  | 4=>0x6039c71c6f1c7cde002020ddfda0001db7600
  | 5=>0xc7f000000700060e000c0c0efbfdedbc000000
  | _=>0
def Ql:Atlas:=⟨12,rawDecor 63 Sx Sv,0xfee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080,gbN,gbR,fun _ _=>0,gbI⟩
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
def S7 (word:Nat→Nat) (off width:Nat):Nat→Nat
  | 0=>0
  | n+1=>S7 word off width n+packedAt word (off+n*width) width
def RO (word:Nat→Nat) (loff lw poff pw block:Nat):Nat :=
  8*(packedAt word (poff+(block/16)*pw) pw+3*(block %16)+
    S7 word (loff+(block/16)*16*lw) lw (block %16))
def rBit (word:Nat→Nat) (freq state pos:Nat):Bool×Nat×Nat :=
  if freq=1024 then (true,state,pos) else
  let rem:=state %1024
  let one:=!(rem<1024-freq)
  let f:=if one then freq else 1024-freq
  let start:=if one then 1024-freq else 0
  let next:=f*(state/1024)+(rem-start)
  if next<65536 then
    let v:=next*256+packedAt word pos 8
    if v<65536 then (one,v*256+packedAt word (pos+8) 8,pos+16) else (one,v,pos+8)
  else (one,next,pos)
def rRow (word:Nat→Nat) (foff:Nat):Nat→Nat→Nat→Nat→Nat→Nat×Nat×Nat
  | 0,_,state,pos,bits=>(bits,state,pos)
  | n+1,j,state,pos,bits =>
    let v:=rBit word (packedAt word (foff+11*j) 11) state pos
    rRow word foff n (j+1) v.2.1 v.2.2 (bits+(if v.1 then 1 <<< j else 0))
def RC (word:Nat→Nat) (foff cols:Nat):Nat→Nat→Nat→List Nat
  | 0,_,_=>[]
  | n+1,state,pos =>
    let row:=rRow word foff cols 0 state pos 0
    row.1::RC word foff cols n row.2.1 row.2.2
def pK11:Nat→Nat
  | 0=>0x160c4850c0238a101c0f01e0782d48792d297002004001785d04b65ffcf181c783dc8f02858d18212350c3e41c4611d6d3
  | _=>0
def pK10:Nat→Nat
  | 0=>0x6e09358f6565b604fa733ea71c2073c2ee042eccf313dd586b8d9af68e5fe4b3424de5628740f3846ac1a3e60678cac895a98e81014b2795b53c24768f4b5cf8ac5708fe7e49ca70222a769981f29eb03425ca6fe2b58bbb7abed367bdb6b04c016578012e65bd4155bd69b06a607bada71a2904854a3d4376c4e934f2ec69489b4540e8f8d49cffe8646bf4b8b23f84ab3d2d116c5a1cf1183aef658527d1e24b70d0d81cd1f05d40b407daab98a9aa965a64b80496ef7fcda5c068d4c77f92127fd7eb83a6b793bf4101f3767d1a4cf4ab4ef4ee82728d4de24a751b2cda2d6ee6a956db1a544de09d5ece26613f38e78d8d6c663296f3e341842e525f7909f1cae37e2f2ea75539ef281a192bf8fbed1790345da522815b82b10e4bb7b829ae9203029be43ff3d7902cfaf024f54092648cb63121271ae9ada423a0b3ea5f2ed7c721be6d6c9a12e3223e6de3b6d62d7fddef85a16df1a9381464f1267dc85d11fb100392f0d44be2f29c1b902ec39248064406028f87a2a0b9b66eb36a50a57e63ffa976a671d1c98d36df8eba842345396c3e32ce96673f7ced34209ade4894e0eee604d74675a2786d9e6ee27696a12924395447f7d2c7a6a5896c06ae27bf2709ea2ed5e00621972b5bc5429551c88f257f2fe897c9773a2186ecfa8a2f52010ee78be77c34fa19acaee8c7b37210b5fcb2f65dfe8d42a5ac203ecd80eff0b04ced6fbd04726ad07d71cf5c3eb204cda73ef02df7084dcdf33d71e579aacf5f9aa0dfdc774d956a11d3a77d296cc6171ed343009065ce2661fdd4e86e1567c47094c8832dfb2298da8c7bbd1684d87f2f154029bbf7eb93713457152a82e62be8edd6f59f9aeeb3b35f78b4d1a909c155cdaa8920befe75bca2dd94b1178dad98be06514b0d10faac5f1dbc3db3ad79227294eb9a73eee26784ef681aecfe653563f57c55e959770df9603cda0a23e9951ea2d3d6d8a9019b4b3233fa93e974c52e526d11ea9aa382827fba8c58d4746c8c0123ee4260e14fcf0c97842e31bbf27fcf3676153743459facb185fd8bce17287515c3a1059ea7a2be2bdd73f75f432339305d9c32a0830f9b24875eb86de67714458ca2c1bd3ad1b374b9606dcc4bbc67b5c26d650303505907a01ac9318ed936aaaab20c23fd7c39054c76ddc6bc04bdd73971b7b450c84881dc65bcc228b3d3b29660aae186cc1a621c07116e58b46c9d2ff97bd7b243d3e84d1637b98d24d52ae4fbeb11e81fdfae08dc6185ca186f5a7c7acff7608c2ad1b73e8b0e11d6da5ca5ebdba5afab5bdd49e5b10736d6ee4c7111fb086279468c4a74a5c8e9b85ec8b0d8d769e895db77eab1d7c41321b08439055417ae9b12b9446e7e1ce34e1efd8294da2be46c157dbcf575fb0d8f4672ba2a92b7513639f8717bb4f86ca7d3b9eebf8939c4de253687
  | 1=>0x1cb427eebe70f72ce29263a20749f3065b3a5dc1d94438d0ddab6944b9dfe07723b9c49023252047e02f1e552516ca016a109e38d2b539cfd6119e8fc805821fd715e0390b578c083db11f717be6b355c9c61af6b4f3f577c0969f555c49d2da63e1a1c0edaca2a3330cac890b492869b82df920f1e99490a407e12b7edb62fc6144bc52d8009a707f0fc5a792703cd022555aae631a83af16bc6546fc87db71b65c87758a1bc82e163fb4ceed431c3711056b3d3f8e64443702e16d2a7f050fcfc450b993c45e03eb78c283731f06c79a723a375f90aa411aaffe39693154f48eae28a968cd5cfe26bd93a40e50f7264486f0eb95ba66679cc8e33822c4500e3f4f4341bff43c9f9b954095a691723d940170ee15113cff98bef231a6571f1d83b9d9f1a53858a9a0f9509a6afdb8e3475869fadeb3e59986869abd2a6e909e28bdb0e732a7aa5323437e945d344a89e2c9e2014e8b686827ba7a2ec51b6191629afb896280345c6ee854211ebc91bbd9953edfd2d15c36ab779b23834a4460ecbce5fc74770f2e07f383f553d9cc73062466782862b6b850579202b599e199dc073f1a0f2f25fa29ee489f7faf3d997bf08b1a0d2e07588aa305024e1df33138bced3613aa1150d5a52b01690e6d76d8ada72afea789315a5313e71638844011ef4c0218703e27e6df138d646e1af5805174902a3383837e90745945619d62a3477a37c4bce1751447d93931d91cd4cf9c47ef14eb03907bedc0c35a8f0302adb7fba4f003a244479e34f0366e26ed0d3ff3f81e25b5bae330755b0f1138b1ab6c401bd70b94ca3c6477d81732cabed749a14c3318f1e40400798b47f5efe480230dcff7eeb300059314d14cf5dcd3aa1f9f3a494b76f0889cd4f395fc5a10fc5038ae08af673261cf61183a2c7e700391b512cbd7c9ffb5dada0a75388bc3f169798274026aa2c6fe4e52dde5e29b01cf06639e82077dec0a6f9b518c244edef93deddc74920aec1f6612799c8f4eb200d8e5d2d2a9946f248ab157a656ef51cdb9b33664c1a13148d7baa625262092fe70e8d698f63a982720607b47c27d601a22d2785301e697bdb3395b37d196ffadcbf07429b722d7342a0f08516949f493d0abd717e71e5735ad1f309a125989021e730aa3685f739bb853ed5281f66dc31408a9a3557b99338d2192d1a6fd6e9256a8bd0e871331c88a45695349a331a5ab17ffe2fabf751e6415d0e225886857e26bee9e25982e3d420f7bd5910f5bd9f6241cfb77f5d578aff1f51a946838835f05025d744741e3629a96d24fd7b2827075981b53ad504a554caf497486f3ef1c2f9a360315742fa231c90f0ae9de0a55ca17c0906772065be5ddf10c90e7b1a932aa0edb70930f60c374d542293aa3a06338d9919a020c602352e0cbfe4908fdf4c2a339ab5d5512be3b95d378
  | 2=>0xfab9102bdd87a934783b147dcc7942594115a54df325066ea94af3b98f1bd41b8e738ffa9babd3fc87a46abd4d46a0c16a70c29202413e835e41c49d40bf6aff196622b28e7a7caae73496bdd1dd39b211f5e00422323212492b6ef95cb740b81a5ace0d9c30eaf8bc1e74c4bf717e9dc45382b48784adb1d4214b9565ecbd902f8ef96a17812f1144292a2f8c7e1e444aa914d6f56839ffec95f3fcfe1ee5da294abe4a7b43778cdc6b41db61632e474678c86aad3782d1bd46350c96603b89ecc39672f7d3cd2547012498900250db623549f8fb6c65639a896b3079ef30f47ea616630346591bd5343973b4e1fc7f776c3f287947c70ebe1f58159f25aa9638fbbbc14e94b1aa27c98bc4149d8f8cc5fc84661b9e8c9c04d5e8a88ede77864bce0b50a04741bdf133baaf8dbb85bfbd514a4131913d67ffd354c63a7f61c6d3f0918ef3b08eb6b9845b7db48a8d5dd352705fa7c07b17def3d344604797dec5e3a7da93293f599bab26dcc5b25e3834abb397cb61f39547e88f73a83669248f69c460042162c702a2a4714cda874faa8b5840a61894c1c48c035ab4ec8d852d0f75a7126c1842ab6da0b42b770a70b2d1e55d698b581130236398aef22fd1b843f6d2970d799a4ed4d1868711da757910c89dd63e2fc1989104342e36bc7a96d8c90019451e05413ed5565650400e87d3c629130a7b325efd4ab3beaedbcce56089c2ac0c6ab154413be0d4e6177834aad276ef47529a03689a207fccf50a92a9c18e784440caaf52c3d55a1e973c239732096a31a0882c69ee32e14fd2250ad2de67b6d8c2b04ec9a1ccede13da998fe0b42549c854bc9a24d6a98d76be2474e56281a03c22eba5ad4c0e2efa11508c854f310e61e9b5bccab0efb81388ad1c1ba66497cb7692d99ed74ab9f5469cdcc6f801697e5964310c8cd266f2e55ee210dc9f38fb7ef3eb2f06e2548145f1fa4bd5956f6d8241770513b5d099521ea76745b565871d88d03cc63256b40b9ca441e10cab8ea7a8e081fc8197d19ef0d38098049119c267235334751bf3d6ef17d061f6d6ce3a7aebbca636d3153fe242ef90216c20c0abe06d8d96aa9d7c08f6a229bd1a7e8247ca17fc6158b67eae1ec148850682edbc18207508ef7f41ad093ad3a300e9d105fdb1a923467f2f89e94a9608e9ead80f52c78a5c0e565566f7acf057d79a0ae5a8ecdf5a832ee7c7f2ccbdffc4fd025f8a775f48fde015a14fff9a274431aaec6582983e500f0a5daf3a4085c7e615ef94a594182f995dd24c3c2c9274be7ec95ee27ce54e0906d5fec7b78ba55f51301b0a7750581a2d6063968b23dc21553c1f210426c8593eeb28e6a2493cdf939f3e4d02813dc23ec94945fd6e0cb485776ec5afe4700ecd80b39cfad993606f4d5e14ca3c41ad22e57d59347c67f065f216946d318261aca
  | 3=>0x3e06c0c80f01a0840f20b40c011000420820d4148394130140b81619e054128128120722382d40700063c0640a2c86088a13c91c500a41221b82680b01421a0508310a1750402681101c1b02a00e021038030128280880500011c0300100200400801004008010020040080180300600c0200600c01c038090120280500a0160300780f02e0740f02504e0dc2105a0b6174308610ca1ac3587b100210428921303548691125e4f09e1612ca5a0c49ae38a7290d2ae56ab66815ab8d800002d33db3c75c2db34eb0d33cb4bf2cf7c70cb2cb4b38d32c34c38c70bb0cf2d31c33d35e74c6ccb4d32db4cb0e2d47ce0172d8482994dd77f4d16560577d4d3bf083c9cc5a5d9c33d83b75da424261b4368bfee772030e052f349d614f8da830b2d8bfabecba65147153f557c95956cda6a68996e77de38dd4f9519d089894e1f8b2660d78d5e9d1c5dc97caa1c2a02b33b7f07882b852cc842ee3b65007e04d472b226f2cc6bd4845fd8b15078b7537af1153bbb68b7eab93
  | _=>0
def pK9:Nat→Nat
  | 0=>0x8a2d4786ac0d217e67fc22e7b9c939a1b1ee82802c95ad36f01f2ff836c8b6fee7423563c6c19b3b11d4dc40c3bb85b6a4114fe9e0274e0530dddaf4131e892630df7791b824f77c073fd313ae33e1e75b613eb192edd19bc04592b4a18514be05c04f0a7e42d6fc4b04631c20eeb3acb3809a40ac35f1fbbe49bf8bfd1c8d4336a733055c8dccb9603c4914003aa06d22cf075a9cc781d06f4640d10ec22c656cbe73bd1ce920389b374afbdcf001090a1aa402ce1bd3e1f3dcd7d89d883faddd2edfe4ae5732614e6f1c610f98b22e8a931c1202a2c1c5d26ffae4137176888d8be8afb04a292ae5d502d49242270832a3f0345a73a4fec1878c2a835d7c0db9c5f1e072ab293e12426fd2a35a47d50020c377a8024c46e01a2de5f4ffe6e282b761d902148fdac0800380dd4be51a8ed4e4e807fd4b942fa1d0b92bf150921158ebe2d1ba73d5347da94a122e8d8987e57d7ab33d2cc6be5f1e1165b276c204373a72b6a02615086d70680bf4ff17e43b0fc9a5c2cbccd47173f51d9842ab92c0a0582879c03fd635072f9d4f0bfd2979f249f0401fe823febbb0a3afd0a54d1d0e0d5f09338b2187de09e939a9ccd30fec418f39c111a771715460cefc1000b9c02b833e9298868159714754d723671c443a93ba2b65c1598c6613b09bf6646eeaa36f121e6a08b5d0b9881163d23c9ea0b8db99cf2db9822cf1ff54125534b555ffaf805e6b4dd37482c482233dc5d50b6798230126de8cae451412a4f675733f4925742b9c33221b7a4fc56ab9264879c676798178796a5b385e4e88cf052affb7e9c19fc82d2abe04da2f81958519025fec54ed75b4a80151c25b0b5d5ada6cd558ea960101957331f291764517200cad0ba6d8b285ff1053ee3ac0a96368cc057f9f4886dcf7f52970511be5327544e0dd09c10588e53e43b1f89505a6a3ec9c4902bb6536083668479e72c3bb78012050abfcdfa09de4ee0f0a03eebfa37679592b771ed1b6dab18d2c4aff5db666441f5d56e87e76a6d9671ed343de7f59a4a8c7a6a9e08bc5735026e6a61eb736b315bea801a17fb9cfdd25c11b43c0f3b31f8a8c0af5fc0176944820e76e13022d53d069375cce042880455e469066b0b3138c5ec0d9247ae5d43cccd68441a071e7fd61a9f275fae186de1f0c3ebbf712d0df2c497690ec6d756713f1de324a0b6f87dc071686de0777d34f04f08aa1e4b413d261da2922ebe7e77b4aee11c9129531afdf9323e3f3a7ef1991250c51a6154170a6c0730cbbc7232a374c503606ee621bef536964e0e9af6f149f860f4e0afc13f5b1b6eb2106d6e99009f80e2874d85663e09f7de4a7e6b8bda519df5733029a95ddc6805c70a688e81b81a87b8be7b28ccbe48bc439b02bc2e14880bcb235c68568865b2a2a6f903d15d168b15cd92515578c91f639ce34fe
  | 1=>0xc5f4dc9f34d885b46c986cfd8ca91ef5a045be84e1a5f9fad78a6e81b0ae5400355f4e6a6fe8fc191c89aa253e6c7e4a0db83a91200b283223bcd37adfd537567f30a8705b787d1ad02b889613fef0433068906e686d25ec3b759ccde0377790bfb2e94a1ad316f04083c4a2c854d31991d971dba73b44e1917d04eec2348ca6191d592dac745538f1572a857cad2c2d361b5c24579392d928178911bc967eca1a35bb6a21e862e522f246d99143f18294f2517ee28843f7558fb405845345f80307a9073fe813898c4cd12fd3edd8158258f6d1933dbf1d3d3af203f5942fd81592bdf6c08a9d60ca39090e76ca243b6b5ae1af7d8e6131635cee75e89e77806787aca4ff3a2cf0e1ec3529e910961eb9dd0b9770aa1ee333ba02b52676232932318bdae85e9e0b95ff05bc3e71a8d3d3a2bf9950c4f06f4c240cdd75a635f6b9a92ab7cd0e190556ed3c99c8df3794bd848c8d40531202765f1499551d7705642446c070cf8c32d551edd88e7c58608e0bd88dff121686d3590fb71723859f6836b1151ab7e3e219f54f86a929be271e0f46a12a57a8830900d5061ac3438b795a30b41280681090ed65ef7695a37902441ea394724d2c69a0fd8d0d17054222c52292260add60a5217ff557f0983380204c4f910d274bbf3f44d1cf22cbfa1ff6c39ecf9d7fcabf57819a815dd03d68d088130659d9db584ecd5c0f24778487c73061649c1adb63d53fbe4b41185632ce741a7f6f3536fcde468113795734383b6681acddc1ada5baeb5654f721610a1e274517c50a01ec4c69f6a465f0593da02f43c3e2921954172ee0ae4ec481f2b086130b16fef92217af394c13ab089f2854258f80ec792896eb5e5456afd432cb19adf030ac33a4ff76c135b0de5e3985921c4360bc527e8731e11930e49a0cd50d9baf727e4d3176414bd4bfc2aaa5fd093a96b9623733ae7cee91cc819249b273629d34e5a9bd480f01ce243aa384b1c4158d41c2137a830c19aad2f987c419447d698cf2a7afbaf3241ba35a69ef7a3b80c271718240f0f5d2079419a6dd370098c1cdf7943ff5d2af35e7c6b4f27c1f573671c40153936a6376e5193a180c68d11e7986d735b8948f9ca8e6d896ac951889e422f06a732a9eb1f5310919f0bb3117661dcef3cd330e5ef9e70912688aa06724ef7778593495afa24652eea92f804907742a4b25aee6c384bb30167072c2248f4bf6faa47aebae1997dfd920303310b821876417fd18bd5a6a9847ca2c437531cce0506627a456600a51aed86132671e65010aad2fab292853bce55b098d3d3e45be93c02661aa35c109260cf4ea7e326fa2061890236f41ea655fea80148b4c96970f58c9406e3abfd160ac7627f3200a683433b3dca0edd20a367023676ccb8473eed5c43d3a76e78d1cd562f3587b824d62ebe939038c1f19
  | 2=>0x1966586151ed151e6386b6aa812c953c3221f06df67c183a356cdfe34c1611ce0c5ddec30601a013a7506f76ab91b911e0320b67aba9a30590984c1a6d7ef5c52b040b6c61ef7980b146c763aa7286a1bd4457a7756ff98cccdadca0d202dc54d450a0f6bc083be730eddb26e7110d5fc6bbc60d96a6ee9a849c3c6b8b7e0a335d285099fd0d7db46f805211cea6847ee8fdeaac5a49ad9d0ac7c1510626dcc694194e797e0ab54ef37c805dff6f1cc189742af2b5ee82398feeea1edca0686bfec114beb81afe6e90518f33e4d429e25b737b510f492a8088eb504073bc6d0f173f1c79c789bce78a70c7c162f8a686abf8ec66e155eddd8f3c6ae413a24b5f18988ef4c0b29ce2ab853977bfdf8b43a5193c2c00a3b55da53c91bbc5b4cc33f85fd2a8ac7334d1e8e60081765c3625083be5f42a4cb7075633c211010d466ee99822a29ecff10f8fb5655cea0cc80119b471281d7e9a35f4ed524245717b4721e2c0bb0ec83a377de3f519154b1b9ad86699f98daacd655b8e1488e1cc629433ca88a5aadd8046cd11891fe96ac6fe384f379b6d4492098325338f1f79d435254a2b1499e24dcbe79493c978c976d2de7f869dfde428dea594ab9d6a3948170411899d466063d9039aef102cc367759724c4064709af8eb7a4d817a8140b9986e936ff78075ebe9de1c48e616b6ff188ee25d914422d11b5019df35c7217dd785f484f1556068cd868256fd1d1654975697086b26fbcd28d90278c8ff74c887d476224f14a9bd46732c916d4c0892aa0657a4af34a50acef1344901de4542b940acb6a69125501588587dd3d371adcb93a9a765bd49d070f826e8a2f908e4cf92921f4fc4085e83094009659343d6a74f925a6d9d19774afe11c90ef8bec02a16015be9ec1aa01ac27bf1a0c25118e2d617a3c0918448b77b0f4c97c6b177fd8e122dbbd380364ed19f3c4b76b4d9bdf8a40b486ffeca7c88788c679c6035bf731385cf3a669a4b95053a76174c7c54e97097b3c4662ce1ce10f7086bf484aff51f772f0abe84a1fff416fe5254e8b140a4e719221acb034bcab498724165397c19d9eeaf16c5a6e9188cc94f9295ec6d23b36178b54ec588e7a5157145dab3500540e1db3fd52ca22f79a1dde9a5f62c471a5bb902602dbc24b77280d4373762d5b92163482b7e806a3f75a81c394a609f807dfd173f57e05c2907785af0c43ae281d5461f8efb9aeafcde88e1fd76cb458a7a519309306197f2bc32553c0abfed014c2c1a38868a6114a3909d34b7655d5ff572a64619840cfa569e1a3ecb3bb0a8a2ac679fbfe5b38c65d5dff187117033c7294f40a4bc81fafc5320cc780800f40b38adc37c64ae4634d03f576428de14ef5e1cc5c7e1c6c716b5d45c6251f60c9eadf653b5e7c10fcbacce5ef710486472ed2c20bb4b83e0316ba8a34
  | 3=>0xa2b710c94d200963f09543cc1c7ea517d5eb8a963e6c1733b8229a31a201e69316ffc693372009937383782afb50578ea8a080aaf398260656ab88557d91e7970ad452d674c1a5f09ea1fa421dbf68c9a88a0a7ba34f7dcdbae009d7c4423dd9e9efe8b5f6201fd14f1fc040fcf075b8db93ec569d6985d5a6ffe80a12c4a3a5ce0f9b8f5f1c723332ef363ffbe0e74e54c95d2d670380ac99d55d0a73d2e490297f3d56048fecb7595c6dbc76800e82f64e0dec310c486de4537b19335521a1fb46b3b3a10bc79d99d4f8fcc6251089d0d7eeeb7ad95f872937b7921b6a7c5c39b127502f95013cf522f46cf67947cd4b95532748c093cdb7ce7f36b77b67a39b17b0f558d9a20fab9a61af283170fdf637166b2d80bf958fbc04ee4e8d5e61a85afb403bc5c7c01d5e5d56c5a540872dfaf6ad7298be0bef92fda4aa81ca053c0439eea2b639ce5da257c88d51335d15f8765b618604bfac8b0d7562c83b16149e6cd82def5141c4c90caf43785ae338e3795860e30f58bf6bf5cdc654f3db9adda1407742bda5ef19cb0e9edf4508bdad0dc4af603f7d3a714d3ea6cbb5e9c3ca7bb15fa878df90649f7bd93dfb0114eade2c2ae58094b03e4c2abfccfab20725f1f34f89b902b46e7763b4b5e222150726760170da4b008423986001bab6e00ce393aa1713f68e164bffce045397049227575aa9a33e2cd9ceff04bb8d565be285480af59ac7b4bcf03d3cbf673a246744eddd66c2c286595a869bde343261cbbd3c2e1c48440f4cccea7845491ca0e2c601e00deaca87870340ddf42544bd46a8fc2e029314f1c353bd35f7bd0d7c86a8d95d6425f05e2334b2caf5665125602e366f1b4979d7327841c2a406829701894261794b2792f39a1631ea51afe05bc37204c5308b56d50d5b025a4bab89b6e516947036cd7817249deddf8f15b57402001fdb7d63a6023f658673cc392afd005cf442067648cad759de9ef6f328c3e89691f37956eafacb5d225bfc52288403436bccba55db089bab038eeb875b7d6e8b5cdcbd4b29c06cf4b11dfe1a9ee8d99447c9953b9ace5218354180d8cf6625fc77f5d9b12083773e2d2eaee90a44d09800cafdff5e012aac9736b105ffc4f9629b67786b12bcd8faf01f7c914cae644c66addceda99357f21e6d92971c3ae5be797191e077dd39d0944b26347b78eabece023aa1c2c824fc472e17f4d0d706ff59cfde9ec2cd9041bee4e5ff7836178a65ad9a12aef734793fdfb44976757e426130b1ceaa2949c5494e8c0b533cc629b0a0eb8a20484d6abbe30e8a82098b080ead39a7fb7e244c46ea6ffa03b7faa106d9e5b0fe517f90d0000248ef59c16c43d6790f74b4e06d50c1787a58482d0897b8882ef6e4edb01bc1176018d3e107e65ab227e152feb0baea7c9ffe3cda8cacd992b49ec801c16f6a1fc9
  | 4=>0xc8a2f96bc9b72fb6f2ac860f60ecffab54b38ec23f1f4f8e2b08dbb2224dfe78975b16db87d4c6056d8bcfc0408ddb993fcc103f4c1a148fe27ee4000ba93903995441f98161d01973b9b9613233de74125e1165a3dc76d3ad25c23a5a7cc3c31735618bd94fef5995aa5c47c2ea1267e6aef927cae97f6b1a394bf03b20252a2b7f1cd482c23e1c64d8dc874a169c5d17e3db83d21e5e4b27d5d6728a49aec604e01286f62a4879fc187f93d7313622137509a9791889c74091c13398731a04e71db75e8375e98a2349487465feb8c65b64ff1d410844b20d2f3d582bff6f52cfa13a3c93ec9e47bfa1f905b4d70c8be656b21d8baee685198862035cb195ebf80f14a98c7aba7ed332f8ffbd68b97a94a788a22d79b0a717a0fc67cc62f5e8fb8d1d082335eda9a009998e7103be13f8c0766a2d8ecd1071b93c4bd7debdcba9c0b82c36164f82f9a3983689e42ee20a686cb567ae58fa7d89d7c85cfb468f2223e94754f71eb99aa211c801c40161a98d8f349375b15f2104bab4c84fc83b87db0c9c9d470ce72169be3c6a4a9da9108d05c138911864cf2ea73634194ee421876372b631f633f0a3d0db0a98d06b75873b60015fec89112a9ce3170ffe792e2ce6c1ca5715893c5557a8ef4e8b7232010a7a41ec877cf7a7b21fe7a00426cc9c5e38a32652b8c83819bb2af0c606a783cef6e51a3b07d21e74c649bb5473cc19e2fd563c544a7fda081ec18f0cf3644f503bb68b287f1587b80434f93d26e8958e6aed0656ea7b143d2688603e2b48bbbc7d3b5e66063e9dde834561d1d4329c6c89c3ca326773c9d8973f7077b006d4d4e1743a9eb390847da677cf873d7f9fbf7e03deae5377481c87bb8c70e78704142aef531078b0886c948195aa50b24f34e68d68e0c105f479008d1a82b5e7643ccc1dd312fc7b0ece633b940401e45469f55a40fcb54d506301ea9ea10f9ecc9bc6e057d938ae9caf7847c36c395d75a18b81be8b065a6908492b96d7f9781064d0917f4fd2bf33ec01cf52db77221b2d0cbc21f01bcf5914d62024a2321a3724b5e0adc67f8d2f80ff34f0d9f6ac8079ac6406133d5a7a1b682255493459b2ff5a5b730c6bbdcfa2ffd22ad59a60330f8bf69d0288d2e52cc4b7b28a9792f51d216808b67303a7ad2d021c945b80cb669ced81cc80df209a0959acc29f2b853d16889bb1a0fe987b2b1bba342c38e3d1fdc31d2fca74b1c8a57610dae102fe32a06a5e902f719d3d4ff4a5de072ade520749b775dd7413fcb4d9bd841b785cdad8703b5a063403e9139d9c3e2959eff029a6e67968e601469ae831fc49b7cb4335c7f5feec5e0e0421266cd8db4abd0cc168d7100f786c8d63a13b55eaacc93ee95038e793e679fa78454a961dfe7e41e16db1498509da048230beaeeff8ba90b26f91c6dc17a6d77094c38f61
  | 5=>0x65af5c259a9493db33abd20074dfe566d2581ee8c85e57bec9be0f3529c0e56a8276721fd4420fb9802fb6deb58adc5e0baf8c6e567ef5eae8d7a6b2f85c803eaf283611d2bfbae8d397e7cd054842a92bb1efc8e151bc2b28a889efe07f8f2cfcddf35b76663e9f2080331fd7580d8f2e00c52d590e65d9c6ede4fbc965607ad0b8f8a3f60dad2ebdb4080eef4787aa7ca904fe7ed02c04b84a163628f822dd3924b0733ed9ef53fa930e9e0b7a6bce840d5e597c7326c9fcf4e15b5a17513bea562eefd5a25525e37eafa48978b9e93a285fd49704bd0059f01669f3384eaabffa673127b5f2a5def2f6e3ec7dfcdb982ae7c082979a6d32b352f338e03cd45d8e03b66d3f1d94964f9fb658e7332ae227cf5a16cdd31048008549eef0ac1e03e6936ba323e6bac548b7d5eeaade4ad73c86027e618b017475cd93a5d6ffcf19485d8a846deb8ea78df188a4cd41014e55a39ae53886b163b34e841bd6a40350e2c12bb9523cbe3a89bed51681635092378a6a677299b87a8a118651af52efb026be45726cd25686c9c4ea9d81d509121c05a291a2dea04b94b14dd2f29fd7f4c8433ef08626c1224129a4d5973b51b0a85af4ec3fef00fb684c3ed5faa1c449247f352aa7eb5c88145c79f1438ee6b923f3c7164c442ab02f1ebeaf5f3e01dc6d516626a4fd80ee49a77b52843787f19a3c127567c0dd740de294e4891a175df0a6366de88c15c589589df9194203101438a17ba0382351eb99bb764e4f89bff82cb0ecc7946216dd5530248e363242f0c9a7f9063860fa05b0c2be9f0a0516cb7943eac31d91738a84f4d9be6ab38e50d481daa613e6a0a9e472f09266cc170da7a9180568f939b0929046669838121bda61d04e6e8bd2f9af143000904c21bfb3597e9e54bfa1d11c6887b4f160242d5dae6484aae6d83db012678e9db4e3b7b1535ab6098d08b8d7833a7d02349d8503b99044e6acecdd6e6fb459522f59ee5639fe10f122979b83502bcbf9d5c86514cb1182bff77c221970cb55abe82a054d255de6a8d3c80dc3b03615ffa8dc624e45cbc1c6409e63675187c30bd1dcc218f57d72690fb0dd125842b3f106b7e58279ec87be142d58309046f0993c61a4a777e7d6a35d6be4d62986464ef2b7ea22447e42c5c9bfe9e72aea406d9d23a35c89c2c5c329d7a47063a626264779c14200752c7ba616c0f47a641373278fcfdc6812a8b45aee5a426011418a4b29c7caec3638ecc04c0d97fe45d99d6731681be56bb0d8b44975832a5adafe74bbe5c316f50e002c3ffeaba801708189eebd6dfc0764e711da5a807bd601b53987abf6624c7e4821c2b1db90e8f2e019c9e6f04c4128bea64fa6246b60b014ce7da9dc75bf225f5cefb92069b390aab313a56ad951928517169b4a950b107eb371daab11e8ae6320ccb464bf4d49b01
  | 6=>0x669b604a287756763286406ad94399a0df185d5b9d92cae135363322db7be1fea6718e71ed1a34df95a4d55a48efabb8acf68be958a9dfae0c2d3e2485a2c070d09f63928315d472426d0fbcbb27c0b2c9e3f667433909b7c31f895947ffad8a5fc2915cf85dd08b13ab1e2ce4e13c46a0290b8accc3e8e88ebab272aa43f6ad9e06c337a3bf055a295301a01c31380f1dd1b7b8b84bc8772594e0cf8a01328e528d9e8cc7a4ffe3b62967a4ea181be468adb3d1096b11c98e96b5a1bef9fba3d24a33c7a191074c8e4788f7068c50af7470ab28647c6af986f7266d13984295c1855b728cf53447537c5d1dbaebe1aff5d97485191c6f08c53212a87234729563c6ecabed4fea858b89c835f4dbec5e6a41d191073b80b361d7dd699ee7993fa3a93bd63c95c66918875f37ac2dc968fb30d9516ed99e1c5156410bc98c030adad15a46204c7ab533a1ec321c7b7924fd705a6b2cd0d42782b42188a7f5ad81f9c7e449d74462d13b8e115cc0abb9b5ca01876392c2f063632c77013593ef110d5b6c2bb89fcb9d4f6e60e3d567b4707066e44e8ef51161b2d47fb90b24042458937e6ad2e52821e9693a3df48c854a855d1688ffe80c05d1e968f28b6e79d6ab8330e90bef910aa87aa38f1cba9f7aeaa4d88274a11578fd257effb7c7f780ae65c7138f59ca1d845a21226e7131a7b7e05bfd0138e34ac6dca9c4f0844c45e3bd8e79a5da3a9d38f2bf3932749661057067d6a46376c416cfa54126df11d2343d12f5f15960bd974386713367371fa0fb1841feda3cd3ba861fa9c818f26912a9c1c2e496e769b9476ea19e0989203eb373308bb3df086ee89a1be6a52a67cb53d077149a23c53c1f7a2a3037079024c89aa6fc4a12ba27417231cd5e3617cffff2cc42880677e6b4d9332dfca480dec68c39e002377d670f43a6dbfa3fd6446095d4f2d218fa8e40ed2bbbd031076761f6bacbdf95320f619d6373e229a3ffc805715d37d768f349deca1b3c9e50381c0a2612fb49e53168babbe14e506cbb0c35dd08c0d24684f412a75667c46d2c141e94b852c20b1009f28785d3b113af3f5ec4b10f09eb059a7b667ceed588ea27990fdbef4d8221c4b35c768f2804dd792ee5b3efee8f2b2bc4b0285a38a7b5aeb4503ea4c8d46c97253ca6f82eb1b4e69c71df7edf62abff23eb08b8dc5d21acc0c4632e0e7c1e4a84a65d0edee06364a4c2e101a0feb90723179439be2624f30640a93ff2c58d58ecbe0b6983280c28e13b87fd9bd64fb2752a3705fe5b23cc9da192f6905b587d34ffaec60fbb5b494e29e8068d3ca9f68bd9aa99aef5e3e5ce177caeb9b028a6dd0e88356f2b05a89ddbd9e86de7ffbd7e2a13b93b25f1473cb6d82f4b7ff9266f5bd17e112a96e92a05a463ad09fa1abf771bc58b1544ad53677a47c1d23be46c6532065193
  | 7=>0x98e82b52bcc49daa6e50fd7943620de6f8d76cdffe695c1a5fe545ad9eb9964b6e12f53f49d3ecc42756fac68507e51a040ea1032b8462124075c01349aba81b734fc63fee09cb37af86cc6a53a5534267d886073e88182dc7243166b5344e6b802822c1afee4336bb1b810b986796404ba7ccf3fe8cacbb7464035f4ed23fc0fce7b1bc143eea0e1194597025fbea03f848cb9e53e1ee233dfb4fb0f603ff051f605ccbdeb062614a7e90bf6c2cd9820852d4c35559b34069aecc38f084a52e635c56787c7ab6a4db750174b1ea18e31a4a82b92e2d18227f820e182e1c03ee88d0a42e40f5435c52827db8e0b0c2e022294ff4c0100c08a2f88699fcdad93ca5b643fa1c0ad3fac9f6843533304881fd4d45df68c8a62700903b31315ba882c7b9944df8ac045191c140e8b506445c6066e9c3fad49e00921a632e3843b0f0cd7e070d12c70db45bbd5e6f771cd3ec0755d46bdfac958a06c5979653d11e5f03266f768ce67aac19e59c33174df073b8c6d002b5ab8e5f2f5ef51924d817368fe2bbe43024567eafd680efcc6de12443e0d935ebda9f96e26de56134f45ba0152712bf29255fa4d96cb23909c36859525e009f3cb45891aceb9f82a00a382e43fa6e6c8055f39f8760682f36aaeb142269d10dc965e81748d0e1b9bd5b6e946c0323e90dd44cd7be7fa66c426417634fb9ca4f747b3f8719bc1f46401498a2485296f2ebf42bb6b359420a947045e0b31520536e0a370d4f99d3be0b65814f6e85591a3526003acf6e61eb507762a3ea9c9dd84d5c4d77ac35f1be952ec67c2fe7f0a399d34e5679e5d3d6d7554b458703d668e40809301c6cab5508497dac63e2cc8e31de7138695b144df3674d056558e0acba85fe6e42e5bfc054805974d28b089beb2854cdb057e0e1f1414c8c1ca248dfc17ad5623e7824d21cb20b00ed0090486b19301a073bbd352a14be4b020e90fbf36081cd8d1e1442b76a42d0b982e61cbb7538b633667cab26aa3a6be130c90eda2f4b9e6d6a3ce1dc8d76a62b562c359692f98549dabec80c54d51201bebece2304b6ad343bf9efb558bad8f93bfd3159a29bb4074637eff0acbf0171179509abfda7cc618650a98c2e1d9be73b23c9938319fe46f1510437659e8ff81f393d666748f12f48649b9ad4184f2961772e544eb6fb7c6f73263563be9b361bc74bf42b799fb4c3826dbf5fe074942b179e00428bcf07483d558b962b8438aae03ebecf86080e8e86a65e00c1d5236e34249881339e7dc0b9cbd6b385a9f39f537cdf051049f733be5875db25f4a21c6aea7ab7690290d07d93bcf74e75d4ea4ccfd791ec02ecb3fd14f1ecf50971e2c109a95b3563c531fc745266677ff33867850fdfa73470c52ccd26c6d3f1cf067e679520865502c8a139acf3930f10909016a4ee019991a1219d52afdd21
  | 8=>0x94f675d850b3595e9e903eaf01dd1fc6910f98ca195c4cde2bef728047a472b3166fe4d877f98c41ace681237f79bfeae982969085965d995acf4c8e1c5ffe326ec7e75971231dd435f857ffa1822912c906e79cdeb8c9a172445fac070960ed12c9367f728756ac7610ef1dc0aeccf10209fbff010814e5a828523197607c99bed1068f03a9f6744646b98a0f94a88bed19c1d3c43e2cf79bc231f83e36f1bfd8d4b3501d00e821d6df5e41d281ac842f452beae825326f2a94cd519e36cb818413d89706219e33c36c58bf0013886f9e86427c3ab02894330321d6d426963d1ca61c14a59d888da668a1d6ad1dac39cfe0a8101ab9be3d7f59888acd0345c81aec2d6ebc06ac13029dbf730a73051b810d83621076c65187c2b81adfe43a9be30a14f47ddf4e33d3e4a1c708f34a841fdaba7623213ce2a4a2113137c2756f14c919a2c79af4b59153537b64afe4bf6de5860d7072bc0a7156c0ec1fa4701545537fb800187750a032efc72515bc2ea00573ad0a15c94b71ce2dc0b61ccb980b8ee1541c054720248fbd80508f05997b4e509eb87f4a28be53e38ed60aeb7fec63dfcfab0125da677971affcc933d43568d190aa67ab5ef627d9b15b020e986b2554819f0a1fc94fea6a019140cada4a5fa393c648a9efd4120d983be52b0f34155b75017a981137ccfdefdbf3100038f9869ced33a6ed979dcf41fa0136c9f79583e2bbc0fcada931d187fbcb296dd55240f439eef5d565dd1e93fdc57ab4125d90a74429472a4aaae07e4d26072309da6e04b7b54c7badaaf817ab73e1f175b1f00cde84d514084c83f5098aa859d83369d8908e721d5b1b8ca5830961c800d12846462b13d2192a307333b835dc052a45cd3bd80493187be42a45bc9637d2985b53e50081c78c69d75424b7dc7ddf57f2733425d56e520ef33b0e99ef073e5652ceed0a03a3933ed5de05b2c98918a6973498a5bb8687ac4c92e1c6b8054a8d3824f915f964373534d45fac71db1f7bfc7c882c75d7086cea959e8f20bbfbaa8cdda1db75f49c41fe4f2801809975d8fdde744fd81630caefc518dddceebeb396a4e6858c4895ccc976e7c4ab26c30ba37b58cf41d4cad1e3c5d881e96b0d9ac93a9f0df18fde9a7097a5e148e5caacb22d36e268fffb883b1f419298d1a68bd8ffe84501fd4beeb1777dfa8433478409966b68683bb306bc80d7f4348cf734a19272abfc512ce819b989c2e3bf567427c02adaa27a9100e517272f1d7f54348377f365e24be7f17762b9b0ccb87c01f7c67db5a8d207cef5d6082a03a38c36aadd9ada75cf8a06c734cc8063875277a13f634be1e1e3f636438e578ec028910b3a42ccb29818e000076d62a4bb3370024888dff40e99ca0d9d0384a6c54aabbe915900a7413de3f6dca8c8695d8e757837c2f63465e181c86475a17294
  | 9=>0xd21a5d4b93c22ccdd05e001a7fa2d718de675d2c93a94de520e1279299b0689c788ba4e94d3ca8be4eb0583b37d5fd145878060764cb1c560c19e9d37a6d1c7c5c7f1da807c1eefefe7073334409d0aee073f86bb85f21f61dedfafb3bd966f0e7abff9d4142062dccfc7637b5bc46152559030484191cd75c11f874c85fe9d5f162d7058035e538464f70c4a919e9a95fefff2a511284e35bb4608541fcd44189d12f6735c300017426763789621b81e8b7bfdec17ca975dfa12a917d3ad642bfa2d35418f18023693b49146577ae18aee4e56acfe039c9f57bf1bafa89d6b21eb682f9813564fd60c6768c33d9f571d971eb09665fbdd41c3f82a1a36dd480c103eca0fe835bcaf55e8a42381edcb25030fb088863127c674117f719f34cb99baf3dd7a2bc0df4380d58721fb33a9186af7354be129f2ad4046c70fadcf0e3b9bcfbdef2beee3e55723b0cba5b737e40aeb31fec9521ad07a41e35e2eef061bf9c41eb26ef389ec9953cec6cd862f3467c775afbdeb7d5796440e4f2d8d1673015c4a76270b36175934e771332276df1d5694308cbfb2d699e5a16ae73cf90fe79fdc565fbe76335bfb27331ff31bd5d2079a8520deae7aa5f8b3d627b294ee4c1534b4f6619fd54237ae8a329725e802e7132a78a4dc5ef01a6718bdf95a278453ab00ec32468b0350a5bfd7ff0d5da997db5f4c310bb1fd6df90f085736ace5508a0ff905d22a590149052522db172103c18387e88b3d6e0f6031d3ed5b00c06266d9d01f9c38ac0772df4cb42c5e2530d1592aa4a78a474b459fa9d298fe9edc283866f72c8752569549baadf2464f3e34cc9abfb3fdc671c1bd49c8fa83fdb6485587fa58cb34ebae210f3f551806071156a6caabca41a53e7b2bbaec9fff9ee04fa8bff682dfe6ea5eff9f9110cfd2497fc1ab8d2052b3b7d9f27407b47bad6d8804d6b431c1a4bd0332bdd130f24deec7504c4262308b29fac56b7eb87b72a63ce985b0337c804aa7a8834f3a872a63efb396caaaeba1ffbe3788c45b62a6a4d4f2f8cd1594c9cc9d030ab722b5d3eab1949e4d41cbdb7ca7edb7bda65c6fb283d87fb8187d968ab28d7ddd7e95438d4260a7a70d650f08e24813bf6b8ce8306402ef2bf16bb6f77954ba1fc497216d1fdeaa93099fdce989e2fe233b2b1b3012bdb1f2f086ef51469ccb1a67e10b100f3e888844cb3081090dd2eb50e878a3062f3939d4999b6e990310a1708eceac30562e7626b05879ef408ddce9905a7c26166822f390b2c33fa20db82c1134a4b1b58b85ccae49d022fcf4e889a8f7600db49216ea3e6a35c4d9888088b84f651b8e27fff75ff0cbe90ec4d706f400215d424a1f432dbc4cb373b0432f7103152fcb4209550cf1409be65bc40cca6a12abc2e9ef2463a7d7140569616bd08a3a346502013042404dcc5ee0206
  | 10=>0xf586bccb4a300ec48d4c9cb1f2c7bd25732783ba5fb30bce44333cb919ebf5f86245d53f52a6f43c31ff802c5c64f65d46902599ffb2a7b8162300663bec6c15a74b014aeb858f448af111a0242465b8ca94d98bfa1432e6252cabfc5c2bf45727010d39d085f01218066d11ce1450c2503154e408d9ec50ce60a3020c86e38643834c5299f02a6d99f45f55e0e172b3c3b9eab894056e70e05381dfae88c71e6938de0ef840bd2e77cdb556e294527c1a77d6aac924d033e504f9835fe2c64aaf76fbbcc5aa6f48d85e52108b1e9111c526a9417387bd26ec2492bd250da045a5eba7ee24d9f3a0d23dc6728bfcab41ddbabf4a7fbcd52b54aa0e469fc84fb966441da988aebe70830925ea39ab4fe9c6477afc6c7b82c74fbd6d050415f66487972fa07c35991fa29c4fe0ac92ac938bbd40af365c01bbf15e56bd12673dcd335f13ad33ed23648fc8737323ef5d5dc4d538dd8b3f71960316a0a95c40161bab88dfdc6c0373e8fd6cd0fa5e369b8ef034b0efac925cac94e0c6343de082e4502be119763301d9bff26959835ec4d1cef32eee04f92aee2f493a6b2b0a65c9c1f12277853c0268310e3cee50248deb64eef5915aca81f6179373112205df30e40a70842f61c0e95c5dbf4f8cdb66d164c5030dddea384521e99071797219b799903e693b400df86072beab5961bc5323fb1a1fff727ed3208fbd340ef503e8268bb0ddbbc1679181dfa05e29636e3f39796077803a95f1023f9cc3914a47bb6c7f660343ff73db7ea564ecd80179bb7160147b2c9767839bd3722bbb94816b19b4619f2d686b0ebee7e895ba5ed331eb000c30da75e02185bdbefec6ddf32acf70de7ea973d19653371a5dada9ab96c3af4de8530d571a02b1c18a544ff80a9a3e58e6956135a247a2c1a3cd2d9a4fab255ff6cf0e0341e5e2bc2cd772a289c894e07de60e90eea5f84df479ef0e4fa245f3ce53a6d2ec41ac0fb5d54123d883920d0d0e189eeda5f811ec077ab3b7539aa542fa14a869fe4e497ddbdaabdaa63b378a1b15254ff041b73fe32be524fd073daa05cedc45a11e14e38b504f95a09a23534bf2e2a84393a73c9ae4cc37c0632a0b484e886e7aeb3150d97e9ed46384afc438656ce16652d0c4de39b6e8350557a2314cbb02aea55b4eb6bede0a97337236f15841cdeddbcecbba6fd7c10fc7036127b9e9c633cd2d69d38b726971ac0c79cf25a0d6694e38cfdcde87d5a4c5046a36cdec01eba91779821aeae34d141c1bc5e9a9ee825019e77872c9480956bd67e3fed068a03300bbd3791f3c81c0c7f3ef546f4d2f210e5dab5815b49badff13c087090128a7df152be05c41d8c17ec5e2287acfac438aea9b631496404f9dc9f30e99490c29650d46b5476268a1d6a0ab69da36ae3468cbf7147421569b6d3fb7d5d5c931aadd74ba524ad7
  | 11=>0xd270b355b607b05a143a97913dfb43d136991d5989c6ed9023bceb3ffc19d763f80f0b954c15e9a4f398ea25c2b0c41311c2ca6a7971efe381234782f183ad4687953a8a8f46cc6d09fd16d59d25dbac9b4cc89dfd2c8624086ea15a6137a1592bedf531ff787be3783e8d759e1b881b2e52da35f7afb2ded7c7a271ba6e30e4ab01df61536775799aea2c0c1e089c4eaf3d1051631b4f373769d70c7040b9e79dd23be8b88b01c345a3662d22efb31d0eeae8af0e1c72f887632315480657e1aad3af5c22fb168e88ade4f0148cce69ccef43f40cc56bc9e17a3251035b8461a36c296da859d1e085a557c67b2098e6c704f0fd7de224250d648c916e57ee06423c3aa2db09584991d88b88cf4ff984b2aa9d29098f762db61a5fa4bc72e4efb8cb60a2da2adfbfaba08db1ccb919b34add1443cabad1ae66353cf0348fd9b68d99701e633f31db5a0245a289b2b8e96f90a7783c99144ce9212f77add0beb5d049115fccd5752ed78d2bdb471c3144b70d8e842a57a921b9cf28146701c3586ac55b04a271868ff08a59c2efbc79795eec42e0684bb18f5a6c19bab64bc18343ef05548ded11f6b5a1da8403bf1692617c470a51b03713ae27f627a399356b59947d93207cca33a2de3691cbfeaea7487880b5dacf52af6e6c4b8878dc96e984a8387247ad8c2a08fd6d4f0e72e6095095ecf3c4107ba763987b03d89180c1b4c141e2dc3fb0206793988b7c6f94cd721501f678b66db222a5b072c0b82e557ae34a25b968cabf7e58e122d65704f3de7ba1d5a910f7d885ec2c0479a5a5bdda0099df83842bb42529beffa3e1f78998cb554678e0008fee1a38a51ba72914adc77ea5ecbc5a065e1188a7c6867a3ab768c03251708761415332ec0b9c434f4c563b9d81884cc6c39ffdcb05f14df064f6cdde065003ace07dc7170b695cc321f7105b28850e5b7b12e98aa76394089b842b5b1ebd150b629e2412509d964072b8f654af4e275299964a16fb3fb2efcaf54db3b96a1301146cf0cf6ddc5a92c3ea261bef6fa45735342163a1192ddddf4076345438271905be6a80846c6e2b11ba57d7c2cc23ff08e0eae041fc92c46865072c2b5aa8f1fd0732d900810ee5d3ec3d70c599497ecfd0a9abb2007a516de8ed3f9438010b1a5b8b11b060a7c990f56023ccc649b2c4f0c2122eb122398b4af6222a82d7a38798a0286140ba1b1a72fe47f09fb678ee98b8073e22a904094984328e9ed24965b15704f66f85c737e842738f7e9628353151cde74e4022f140732ad8e90b291dedf173fbda141a38e3feefcc2a0f92c5657f07f108b2d99b217f31a9b4c9f5bbe02c2412de8680df94a7b0e5e83ad9a7e07b20967b87da2e6e7dffb6883a8f31decf3d3017d90c933e8a1682778633aa8400c30cd5dc4ac257654be8b61a9edbac49b34398bd50
  | 12=>0x651322ef85763713eed537c4417d90b19a1adc5170974b22c3d01a5ef5c2ae872b0ba106c81bcfbc4444f16826daaf7b799731dcd45cc5abf3432adbbeb524be31aa0a868fb1342ac1bff72fce557c4a1ff1c95e4d0a6afd8d1fa0bd8df72268a25b37313b8dd650f4fd9651a8b5e147b246a4a2ea6a970f8abb81da1c469fbc1937faaf7a614414c2f2de4c80ac55d2beb8bae4730837d8586dde091ada067a145d880fad29de7428ac94401562d6a6ee896dd6d4480732567b53be80f50662d24a9f4887a22917440652c0d928481b332048b2173a13e28286b6a55f9b8ab4e8c0a7d5bac1ec5adfb19c3bf7c2ef66f91768c7c9dcd5dfb6a18e0c84bdff32c0121a80f5815bb827d5599b18ffdac97409df928044a0429d010e8f0f4f28a6c68b2ef1f7889d6cfed6e580410588a9fbfda9362561e60233ebddfea0354d8c62a92c1d8f9888586ec9d8443ef878ac8e1e0412b13897e3c10145c948f649c43837b8f24bf29acfe568778fd5fed0a411c62f5f7c9022dd35f3ea7884ea62fb78bec882e383daecd5e34a66fde050736fee293a50fbd0dad7ae3cb9130b4b528e8f5c24054d9d9b66458fa5f69f22325c0b6a893b29d795ec62ebeeaa737877ea5f8ba600aeeb7bcede82c884eb12df3b17c2103a087aab3eb9db34f8bd51d21de9b0ea4b23066a7f6d68bb369f6210d3f030a7136b9936e33302b15a3d51bdfee2e9fd07aa1a28495246c83141e746f7d0f3022803059b5710655c8e4bb4d263179140050a6dc50fea8bac5f82192285b3cf4f95709c1003c4864de0bee23dcbd2d819c5ce5e03f44a8f3029d54d13c616069a78f1eba11055621b4a0305607ee2259f9ae9db34ef610cca3a6d287b38dd16cb5a600e31de3764a9996b61f1d8024a59558535ba088a28ccf943497b89c125a2e3093b778b25ade4d0f6a5cff3c2c1900f3e4bb264f00393485a982ba6f3d7733e8404c5e4781403e35ec2164503cc2adba9ebd48aee9180cc93f74471d1a057274c053069ec4bdcff59214204a7dcd9945bcee2d545b41bacc15321d2e020ec385199f875f67906d11661d3f8a4b633dcb951e40f3deb8de231ab4d57e710758743eff18116c533821cbf560767b347f8c7bc5a342feb690e6205c1e038ed62ff0f0b1c3fc7620c65376351190e1b11c16e774bbfddbbcfda579f542fed8977c533339e7ed9ebe8788855270508d2f1042e911b5a5dc6e6acf0520dcce6d65e8cf7ff016e43e6d581ced706f039e2a24d83018575f174480dd2df961cc9d1db47a1d81f87daf5590e9906c53c903c499dcabf46fb6405d835d3f1d211736a5e6d06b72da0b4df357caf015c012ea7e1ba8d4f9a07d94b81ea43cb56eb0801bf287aed478e8ba21f82df64663463b49a8fc79577adbaae92f129bb8b795a78c6b25fcc269fc2dda0e58a8f0f
  | 13=>0xb4a5eb7afd2b61ac4265f188a86f8e8aa53fa6819ef9655149014716c375a9ee8aa52e4a5c15fafb00c80ca8e646f53765c3308457864dd7bdfdc4058c181844125ec00dc89485687a3f38d1a688d337bdc0635d600c0d38f5a779ecf6ccf6b07006babeb395edb3bf091bed7c076e4fc704e6123c5bc37bff5342af38f571011ef151aa102d28c1f41c951ed9f13491ea37f7c69117891e17473fad3043596f5941855aa930365681c027aa8c2207638d61e2dc5cca1da9d3e3c4ba4fd4502e2ef10e43ab16fe9106b95fe2dc8141ae81f83a9b0ca03c3d083d4c7b84c8a6c14a878e0ca8473c803df0e7353773389c38963cfbf463d5d420f97c80676ddbf090b8257dd2822ab300e1628113362158d0e44205cd6f951c4773b330152004e61d11583eda67b082923cf7584835c98dcf8acf0622b20695a17a08ff4d7b529dd9f86fc9faebf0566341dab7c5bb032b68fc2a68124bcfc314a376891fd8e08bd53fe5ba765fb55c13227fad0065ac75c8ee6a42433b1a66d57e2a6cc832dc1737b47d7cf2e5011f85c116eb12a4c434ca0a9b7c8ed6082fce47175a77cd6067e01e5202ddaca43b764dcae646c12f0a9eac8476e3f81b33f2f491abd07e9f090297f49d019d29c861112216afa4c3161460d492a56fcd660a942074156dc981650182242ecd4adb168a1d35383eefc613516c8b896ef47d20f4e145b301c9c2da23a9b99fef6a20b399470ca09ab0150e798be24a79b57189c0e13ccca4a790fcc52c7bd11f7e6f0818f1c4eae837c08e8fe2eb823eb48792d0fac4da2f022a0f012f7be095fd367602a6f654f624c058049d63dc32b3d6fe32d1f2d89e194700b0fe02591a6da92af6e9bd50d8539704ca76ac4fdc8937fc1a800a5cdcc3a0cc50ae4162d17adcf4310222a267f6e75f86bc2a4c4069698ed2b33d6a457f490ebab1489e500be8d35a8343de9d97fe35e760f987d885041585b2f2c165a4728657ff37e588a97693e7e5324431784d7c6417a26f9b5dbffcfc05382a8e49fb437d0923eaaa5edd3740bb7d9114fb6998ee2cbedde52f9ba5876b5d1c3b36223eb256e26d8bfb3f97a7d4ece55d0ab962b64525420d6e8b428690486bea8eb2fe02f5054ed1c41e467fc447a41b761d3a78edeb86be573fc453b298de263b39beed7548e46f5ac570d006f0beec2be89630777d6de9ce7fe482f0907804bca1fe254a6cf14f071ac78ed9a0bddc2c05292fb52f79a3263a290805a6973a7ad6737a9e58be3d1c565bf38e244dddfaa44b381899b1d98e263a1076e8757694726114366b53a48acf521c33a0b26689c2f2cea77e6568ec3da624ce672d4c3c81648e2eb54d1cb3613eb9aa5d6a806653c4d4025fe44284db1a0dd3179a2c09fa2e6621c0a4c8c3d1cdfba9ebd81d005ee4215226f46bec4b8e383e8c1e9498d8
  | 14=>0xb39f5524e23e6a3a25e921e581a9b2613c1f8344774b3acbd8572ce104126c307473ef6730be8eae1fad968c6c3406f9b7f99e5cb4cb3e6de44ee384b57624e9650ae5f5809559aca8f2819295a0d24b9dc1bf103c60853c2cf54a07bb73755c190dd36934c66fdd73e1175bc64ce98bb6691ce43fa4edd757d4feb75e23aceeac281b55928a3450d538d11444620ed76cfa05751bf1d9f3308f940153d317d32e768848e57071fff95ca3f0adf86ad43218c1a5944a2a1463e5bede6dfbf0cdef005d57cdb62f91efcd21eaffc989caef4a6d6b467af3691caf04904100caa4944a61a8c33068a5b9f750c1c11948e81c29822f0f02f53aec9922702a121da6734595279a506d22de2f1e77d73fcb247399f53e8a4296026fa765353fcb922e9b8623f61d4f20f3f96d5bae15c63bcc132ce246c4ed98a096fa32ee0c9305dee425934432916e1423f4970247f40bdc3cc174d98d6155f7832fa9abd469c75921c87a2a84a210d5615936f923229bac7a236d0e21ea2b397487756f044aed472630b03756e8ba49e6b73ae520b1ccb3ad82cb6f9765dbd131e700225c3d48993b21fe82471aa8ae36f0788046819e05e052d8a4975ff3f00d890437ae23c60d478aae932da8fedd0e6052daa2dfbaa298388719ef026b9a9e2104867b2dbf3a29bc64d99ba2a4a496000ecdb0af8dda28f19511c0ebfff734c62a6ab75eb2d1680fd883dbd1c0f705f3d2bc4e0bba31732acb668c18adce580dff23c35dd8a241a20687c0bed5edd9327dc5b9adb44d898734ebabe4de49c7fc6840e6a78649835e013d51ec139b838f8f02d626ad3861b8052226b017154aeb5e96a9807de2a680ef0dfcf690de9ce4c93e7b9a72ed990ae66b0396e4d40c62499889bc8841871188508bc47517f0755c06accaea8d0b1efa7db5679432dd46792040a810191815848bb7bf5efdb050f3a6013aa2869cd71e0b013788995534133feb971b30b6d7cbd006ac65c810d5bf0978f118c11109ce19f0a24ee51b3d27ee487a28ecc5c7bc69dc9cbc172a5b296b853ce948c743478190ccdccafad3a9dc699e604ac58cffd3ab2061a8dc611d03615265a24bc8a5b3f9772ab0c610d6439c0af8b8c72a7310b9a3152e08757168296d07f2e87fdc9ba8ef014a1438d755d9ec3d3eedb04600a7182a2ce6d0ae019d06a2608fcad9f704305c4f99fc5949c53b4008c823febc0f7c14fd4508f2797cb80d19bd4bcd373205b982851aa26512fb430edfd967954ded4ceee0b8015800eab00a3b56fb9ae7561f5be80679db1e688c4c215cd841c2bdecb8a53717d8d74929fcbe7c3c6f21340139592d6b0c7775e80614f58667210dd859ed19b910967dacf1882fd30587339ff565e3f8e7270f37f5b900f5996c9cafbcdfe09818da4e5e5a73226e9f4fb6bff1f8084728b9f57f35
  | 15=>0x730be533167da906717865bfc577c554a73438804df7341688b1b7f2da558b244dcac241661f87495faea9f96c399110dba15ae6a2bd156a13621694b9bef81e71ec1f5787d3a701c5f10496d180676466a16ac4d270da3ce4b1f0b7b1c103991edfa23db6b015162764416a3f4f9fdaa47964998ed7c2cd2571a38beebcfeb8f5c32aec72bdcf87970f56a78656eeee7e62d3104f6aa9ed5fc132a2c183a411ff11a04de87cdd28eca44b09c4e0e860aa803ac81056a6175149e7581d14452e2080860dd031cff634482df2bf179b24c1f8938fb1527e6cb7392cf510a8065f8da7ff0caf94b2d5445d1e741fa48cf1d94425fd010a5643597c5aa77291f1a88a6f7a19340f293b104b021cc206962f49d2f30be5023363a34586b3362deaa21a7f1b45800ed3b2bf9753df975c6d85e88279d49ceee822e4b6fd51f519e4cc62b4e144a70b1f333cf03c332e26ebc1e60c8a20559f95c820e5b1161eb8f677e186a45f75c1e9b701cc1996a5aa3344d0170dda5c40e68b485be20550a00eb83d362c0451c53e2c189b3fd806f8dc90e0ae3bb0f3c1df34dd659553fab59a6e854f909aae2dc03bb40648684ed797c3e3706f70dfc3cf42e26973fe5ea0e8d6bcbe18f3975fcd44d6d61397d7393876ca50648255e8832290982532b8eb44c50a4e5e8c566372da64ce7f01edf8b83095e6519709268cd5ba0944498d9ac38978d8befce84ce8f34721481d4cfd6e1c4aa1e655875298c0ac3ff3d6f3685154e34a19434976e49edee61e9a6e5261180a39c5a33bc26110b681cc6447b2c0b3cdf4be4f8e93b40f03e837393c46554f0a5a7f1213ee10b3763b197545b727bec40109c45a9b00d491bd7c204db7dfedfeacb07793378a722604583633d54c20e75ff87e7b54f72b068d4b55abab1fd09ad3aabb39cf6eba7ac79f4c1d848239853d05888c7c4f78d62c1f14a7517467c7ac2085f02d342dd46314d9901ed6422f684e56d5f1236d3d8300fb2d3ac02381f46d512e515f0e125a5d2d136236ab9e4f01e9d2560091050ce0f2f0aa23efa9e653c9674560289f677e9d66ce446a717c72158ba1212c1c03561270b0e056b40352ff2a833bfc57c9439251b0410bf68c7d2bc996c7645103f270001ba851406f5f2d883ba8f11e4b95510763b58857b2da9d94da7d943641722ffa4073862502c270f494163619f91f10ae4992d5a28fb8e71b5b717313cd59fd002afecad6ef49de8879d24eae0d230f82a6b89e1ae15fe80c45ae5abfff75a98e3aefdcaea57f9645b1d1dd2458019e9752acf5fd21494add1f0704d7ff64a470db6724ef35edc27374773681f01492632fd7c0f2c8e851be46f7d03bae9407f51fcb4e2d820dc02ed48c757afe78b2815afe6be2e9022817e0604beac31ce2d77e2345c4084af09372020fc78e176e520c434a
  | 16=>0xfdf9c6283864d4a5779b6b04fa0797b843cd0d1e51ac3c5b7144255957b4c7c72f020b1c48d79ca3f9363edea9ad7a12756e301f645547873c0ad7cc5ef3a67a9c96b1853fe7e77b50db5ccc90e39f4b61f310679bfb19652143ee28ccede41a525c27969d95f8a4c3c58771486c8085901d5fa4e9aa7ef3c90392f1603b17f8a35c326fcdd5c5f29518d8f29f414607692d37423422fef76cf10a7ce9e5963a7a53b6b7010197dafcf485d5ebba2c814a91dbc2e157e18041b649af445a47a3d4e37bcf26bb6bcccb59adf88393853936bc69e74d59d8f92a4ff2fa59ccd943a6efef12ebecedb33ca7934924ddc9b7ec2e49867903820f140371f148b6b490994d7fdd69c5980e50bfc15cf8f21e8f2fed97f7d4cecca228330e73aae1f0675e2ec0013d389f0d843edd868133113a82d9ca2c796867c3b4afc0538d7c231e434d5c0fe551c688fc0a1f3c3b9c561c00ce3754fb16514ea903e20c24247ba19cb50f986461c66b52c08298d58c9de36b677d78dded2645dc69d199736baaccdc2d09ef76de89cf9c853919be9bf67de015d638e16331d611aa609e44f78d1f7304250afe6cb4296c93b69dfe693629ef5fef6f0b749345792d753ff60514671520c2fc1d477e652e66e981dbfc0ade6b185dda0efba2bc9165b844d21a083743a5e02ff3a520b6b165eaf763bfd85188fa7899433415de8bd954bc9eadc7bf38a39cbe9253048ebc39e7467ca0d3440c4b8b40b5f3004286dd87cf71a29442184964868449a82a3f15dc3cf00f7ddac4a2d224cd337ca6b7e9f51ac12765d43b427c0341775c8a76cf1f7b649522b83c861309467f30bd050160dda012f8173d0ef87d870b4140b52e75b32e91ad3e66130c83910985f7120d053b7743c48f77093e095a684f1503c1d84c2f885c06cad1bafb9a021a9f8408e43697d8ce293a89ebcf50a68f50da00c5d6cba0b4e207f914ff1c252b81337fc880cabd436fd37e67a0687335cd81927c7df656c2e45441260a0300520e6bb65b1a5773b88b0a08a941cb86afe18a7d9ba752531f36f4195c3ec18978fa989af2ceb64cd160c5712badecf2cdfdec6cf0d2fd502abde705292db6c72457ddff6dce24a621cb36d9ce57adf7f62aa842f85d0d637d5a8c1ad67f1d41a68b57cd24ec217787f3e9468fbb987a66c8f4316c0f8717f818b1040d7d71cfba732b13c29df7d5731094ee999b3b65757bdeed52f873b9d112cd5aa68cb20002a8d1d3b5de96b85068ddcb8864e23f9c0e45c9e499b31109115687213f72824d0f914a51bf729435fdb399973e610f2ea492b886364aab97bd91b585ffcf9017eb7e571ccc87a861f726f99488f3a417f55fa68266010a08bfcedd3d5efafdff64215e986f53abf503dc6a9e7418ad72c2751fc85f11a488d711ffd26fdb0a721a375b9f3c69d70027
  | 17=>0xcee221fc07eabc9abf1d11ad9923d3bdbf3e419545894c1587d9099048f2f16a2d7be2291ba62189f736f69981f74da94625589f3e1b081e634b0e96dd07c0aa128b1fa99d981cf77e291f2ef78b1508b3e77c146e5bf5b643b637e927be0d3b2b09ae17c8c0ce3b1d6b45a20abdc47c3fd902110ea19c77458a0270ca4b594c354497f92c338b488a647ea1145e45e1c733e455b80990d11b611dda6608381e28e985b474274804eb02b1dfe6b03726dad20dead41335162be1fa8a2ef47f93ef73a86ec920f9c8fa86fd397da0becd4bd3d1769e0d1855a6cc49ff5d471394a06ca19c7fd62adbfee859525d021434b4c88040e51417c929afa0cc15df1e8bf77834fe1a0f65b26fc9e773d768a0d596bbe70971ee11ee8436bc4173d6b682262e67d7bedffaa62d18f9c62384780787c56630f3030f8519c03865a9fe6922cddaa4072a21845fceb3d9c458a5fd2d5a65b518a581effd3c0f7e1fe12e825642241c3756b4a2d7b378d7095a7932904f6c0252188a0ba788ee41dbb574e3a914d931e9145a16e9ee3d66690152029c3cb73673b4bb18b01cfa7ed4e8d37c20bfeb5fbe1774be75d6916d09e0704f042f12f34f201ae65014cae37f1aa59692819b026709cf48910e484dbfdaea31886bb2be17815f748c8793b9cc0e1a363f6f1305867915ed430556149c6b9b5a29dc7e4a9be55bb920673908406962748ed0a9f5c17cc591851e484a3106bc5ade89d151d4aa72a63152fa053150c2dc157d8be14fc927cec702c59234ca8386ea4f5c9ea34b60eb551f3ec56ce488ca6ae3b0537fb3312590d8a3b1582f08ccabdf98b1ccc3f6e9ac125ce51b136debd31280b7d041086c5e7d9f41035ff8eaf06be2d54e3fc2183034f5b77fa341f8e1b7f8c5e9a081b7b1f7d6361bbfdf47a4c3ebc693018bb9bfc82e2b5e3b81753242d9e4da66758f0575af5fac35da3d58c3c511c06d12250bc8c3132df459e225feba1d6dcbb5017afca3b2d8826381f43c7d7708860628b9edf15eda6704aabe56e25535af30c23e09ccfbdda781b6004411fff10b0a2810ca18d0591b7ff452c6922b91f1b9909f9d02888c05e4a229ff4f3407d89ceac114b781961f01ba8ed4a2ebada16a7e05f4eace1b80053192d640ec5485d81f902983c1dd85bbd691b28f9eb19e159ee998b7792911397d1453abfed13eba64e2b04f2a92e974de56a142961f11a3f684ee4d80e14dace2a7ca207915cdd8fe61c0841e69b61fc694e8a2abd20abc1ffce2f681d63dfd23be8db16671e297fb6b1dc19b6eedc222a7887fbcd0c13d3362f31a7de648082a64c2599f7bf8410acf22cc9c423b453ada6920950737c226b8bcd8ca1ce7dbcba6152870ffac5b81e805dbc2bb142d01049b65a01e694cf5b96085901e1f0330cd3f686f10625011376d7b61b352f8d203
  | 18=>0xfc6c96e1eb1a640658e74a9d5fcc9280e4163c9a12544853959acfa902f0c7aaf7f2f83fce6d37f173118f0ec71aa518e6e134f825f49e466e4d7c3741a31354eb199727dc935262ed3a4e5330c1463f950ff903dfca658a4f4f75f534585ac1bec941b17279274c339ac4e43773331b1e152ba51e657e39be48c6184e2f48cd6a022bbc88e9ce239a138a44896d817548659bad2c1df0d8307f21cfcb660a97bb976f9c5e08bf77010d29732e1f210559b1115db6ea499525408cde70537e2cefdc5b7f4c6c5dc6efac119d5d38ba3eb909105fe68c1c53e358bf0f622bbc4b21a9cdd32969ff70050e22a4d287e4cdcbed4ce8c5243d13f6f3983c8a467d405d273a8ca25be72a63abdcfd88e821e8d0cca779f0cfd0527585a0a4e4521ed45c3a580214b203673af1300df001a3784008f6389ebf0eeb911ee53082621da38dcca7afbcd7bc8f5fb861f06b51cd0fa4a27a13b47dda0430748aa802c03022696e2ce3ea3ff6d87f95784b1670982faaf7f2d054699c4c6ba76a5b47beaffd734602509709c41b66f260882281f1aa039fbea0828c506894bc324daadafc8a6ead58a1950d4cdfd0e3d1f1f994689ceee29d44663d8505f3c229169e56ae21fa3d267ef97a71c2deb811d5fa5cec1db1bfaef9a8e061c5e65e752dcb6c7e5ebff55d6e8a994958055539d9229b85c07e3377e0e5ec2e709c44ea7ec85f82c81624c2aaeca197378b2ed6dfea79f905b0a08eefa832bf9abf11791a7a85f759963c3710e45966fa5ac1a14378be0bdfcabb0136382866c5b049e26138e7eb95e7a59cca7af44f5c0f1471eb41b3819090f33194f3a4e55c38cc96f8f4582699046c4de9cf6d99175e605fef8a992b1f6ef2bd2223a11a9ebab8f4702ed007b58cea69f8804486217e9eafacd2610d9b63b0ccc6a1cf80d8c84900c3ea4a748ca25edca3fb116285fe0def1da9a51f941a4b1ce3d043152113047a2d40f56ca8372d7f73560b42a7fa2099f5a9b51a8bf2d9e5be2dbc34007acb1042fb190d4cafbc6a4774e60c1c60bfc84931953f00fd46f95bc84ffe21d4a3fac13a4bf9c2a3f5f3491d114d934212936e36e99523f13568979e69fd281568ebf018f979eebf7346b0598429fc9497b45be592d07de1ea03234ff8c62200c46990fb8cb8187fe9aa99eb5007ee0a2a0e9519b45074ef755b9fce009d979bf6538d5b5e8ae1080e628b0aee59f674eca937dddf164ac00bebe14d43c267403f473ada00274f3a95af158d8e685a0ca278bad6e5c2a2b13b67e3b357608949b35906018b4cccf3cd2be3dea3846c334a1d54b1dc7989ee73cd36cdd0765d99b6a2409f67c454ac50d9e8539c5a9dd77d08e73f1c548266de96c4c8f47b6319931c6baf9d001f33a5a41684a9daf9cb18aeafde8ab956225730dd7c6cdf7ed1ec72ff54ba466e
  | 19=>0xee0bbde27b1c45b550944855c7b02f1d82e5c54849bcb61365b8336be651a74866f378a3028318d87e9183460192e3d3fdd773c18918270ddde7334335b66249f0dda1c189614d0db10620dd132759e714a83640d029c7d3fb6ce6b52d2f5b4ab97d7e67756241610118af30ad020b02f5e7200911665d3baf9c59fb08ca34934c1a47fbc8a4f686d73dd98f12b4a59eb1419a428646b81a99fc2b32a6e2d5ebd18f7c77c08fb6b895801a65e1109415d9c677ed375c6ec10776de021c910d726979b2f5431c8f8c6d46336f393bffc1424945bee84b9cb945dd7c14e7e4aa7b7c3f0e15b89b604f65dbd941086e5d1f994d666da0942bba8a02f4998929f0fcf08561ce505ca9f2f4375b8d72dce6e0364b25017e46c18d46b30204bf064d49c3f427744596cd0feb95b609fc9d89e2a81f03bf77f0cb0cb375e9ef925aed75100a8248251e4c3185c7d7af99e40fd322c3082aa8a3afcd43d37a023076971e88781678b3de63cf0443d5d6a4ac45beec954d47ca61b34809b869ad420cbb080a3ea1b6566a5c4078af00a163b807e16ace4159fb9ef8a9f2b50be9009dc601c2a972c462ef3ddd6ece09f92ab2874c06607b64d126655f61fb4e0fd10a4b9223e3e70d9e06fdc6fa4ec5e9e304a18fce1cd2e42877012f74f505ddca8d541528cc2998afd0d20006faf0699074aa5d800ff2a5dcfa48a7c14ebaf24f10c88676c9d75496324ea5ac27b93e6f8b8518aa31018baf0b4b2518a7e948e4306140c8dbcfb68e8847a8b16ee939bc8f5d2a352a2429a0850f8dcf58fe3ddf7e0a5175b1c6ad99947a71293b42febcc9f4d3135c01e7aa4f3e5279097544300ab551d82520bd2815420a31d4cd4cacbdee90dc96c35131e316085c01fc3e62c7dafb49f8e0b9db055726883a07dcb4b8637778c2730c6ca6ecbef66dc91cc0f16e2a1c88778ee0567ca1b8ca660f66aa0dda928fb2f589c962bf4ba2f3b4319b49606ab8c5af86f1aec0537b6a06e7e4dec845a21186f006f0595f00fda0860b2e7838900ccbfd6fe791dc9e68d9c0c31346cde82ae06f20a43ba4f555b917e7a609c20288939e192898b33c7a6aa3fb08c7d68b814cd3b0e3003fdcd137ab0960edfd282bdb7a459514c71f2f50ecde5d23014bf2d5f27be757bf069be77adf60fe3b93df3c8cb75877a3e429fe4968ad37d87950b2e7e6beea6975acbef7faeee061c27b1af65c74fdaa68141dbab907d0f7b1872eb7f00387686ae96323df520b1f861ee3bf8cee243fcb619d5642c513b8a130744fcac2a148c3b577b64d2d7e154f694ca0539f21637077d7e6fe6e7f248c03167e2d09004d7c65f9681695af6719875337b829e3c891b3e58321701d40c4e8c9beeb44b36396edb964a3d732931433b44a9ab181e81c32f6d19fe204c2c5bcbff48c4570275983a85e7a9ca0
  | 20=>0xbf3224b48c80fd6ac8e6cd7b6257c0956268bc6749136f28ef04d7bb0a75019f8a7270c72814c5dc6db5334d8ecea83f40a148f44d70581d7d342e17ca75b0e40b655f4c4179af04e7012a557ac23dd897149ef53b1b0bba7d27dae05ee9ac936492ef0bbccd2dcc0ecb4c73756e39080e2efbf920ff8f4e705462edc36838d44e82b2de4830e2a23b73a196e9a6dd34592242ff4e2b0dcf25afce23ceb0d29c8cdbcd2932a11c717447f80312793d549908b79df9a4fc9b8e9321802313adfd080debb3028482ab0293fee392f4a9ff04f450c3ea6ceaef0142f2b879e672d423c1b0213dcee4edfe06bb0d3802b102467ffb763e5daeff7c415a96fc53d453f216866fc609367a9d173c53d0dc9c0727679fcf55a6f1c475e5b370de73c40b4f696c123ec63f86e1078c8fd926797d7a85f43c313fe80750cf5dd86352cc35610b5f4f4467e1eee6e5c727f40438cd5aa15e14c3d15c6f7e2af84c2d409546b0cf33d480a92e88e35f0eea3534cea8a9a230c80167091758fac1b6d1e94e32fdf894072a8478e34330910d29dc2de87f9e834b118bab685fff08307b4d0cf5589e249ac8ab7a9f37acec4328be512bd92cbbbdb649e8d522c86658c0f9a5ad78c8fa17bfa8881738b1f5ea2fe6ca14aa576b46a09feb7002a7903179bf82044e036b6ae91888b33721f100deec378635b7ab9b1b933ea2898a66d0c5897e4da8c70e264a5883063f0377e61d0dfbf6c4973d3300487c0eeb4c1eb6f155d7621a36169a4026e42963ce4207a45184ba75141f6a5d06527c49cefb6b256b3c08662080dc47de09263905cbe7f09f09fe121dbb919db3eec4a37831a4ee55529f2750d865b9b8b6edc124a24cbfb5a911d588b9e9c2067161294f1b48c05dd9eeb44fe705e9ed56731990b6daa2a7865d3578ce28674498a6542a2c1d7bb26ac97dcac56b4cce8af056f766301c7b5a0f73b28252cc922bac9729022fc777f6e8bba57f374f1d2a4c08ef40ef47006ca7f2a22632b98889e4a94cd0e0ce4659f31464eb6ecc532d67fccb2c764f5454ffcb9a9f31d2cdfe80f4008c507e18c12f191b99ef5a354384a56514be9156eecd4736eff98bba69aa79ad443008ef9b4a32e226a036c9fbd6d5e1ee05ccda659874ff3fd2a1b8d432ee8c78a33b03c5c78b8bd83d89153e700be8ed545fb9d4b2e8c3346d0a96707caf7ad76c0d1ee23601523dc2c33cd623e6ee53073b5188bb01d730b85502d902ea6a7cb5234223d68bbccedac1c063d8b90d01ce8becf502f99482f8c88137f995ff5b45dfe5f1b141fc9321a5362ba3b1eea4ddb97bea5aebb701041f30da0bd4360b541f42cd60577e81cce872245372e0c73f46acc31e401e0139de2e934ae68d0f16c79bca992687fc22e31d50255a25b40e0f831a0496583d1b3612d9e42f25f8c3e367d13c
  | 21=>0x4c797dd0d842f84a4fcb30efa3e371a0d2df7cfd12a97cd6d052d62c675eff5ac0a7df531d6b13029e863efad259626b2679a91bc6c39a551b5931862a0db8a2cd5e9f314066875848edaa0448dc5654c4ab841817bdeda2b2770e5031127efdfa4f6ffa36e83a9250c9f48adbb08693a7c081f199101cd1711e09e96fd7386b4fc4e38d945c634ff7d7b2dd4669bebd65df1888675cbe8af7fbcd03923eb7a9294910d9ef8534c0632e478e16d9d6714a5f5ebf4766915f48160518be3b429f5dae3a22a9c1b76f2e50b90cb5636a3824895f8e83336221fdc6e80334178dafd5f62fe57cb4ef45cb9448bbd87522fc17d76c79416d01f39c9caf9786784b8212ca12bf02fa000298edea1d16c2ea4f0e9a47bf7aa3b657f0042f3c316fe7e32b9fbdaa7a3ecd29d5ceb55d1c4c75daedd02820442b5c4732f94b0aea833a025c4d8c1a539a07d4cb1c4de5dd88403b19aa734d480829a4911ecb0561e6a894e6f289af02a9e5e912c4027b47142201771702474faf6af77bbcfcabdffc94ae706b2d01a08315bcfa0a87007ffa92ac2f4eb3202a71c57e5bf0ff4588e3f494074dce0ae585f3611a837d23250cc20e4c597bbf7742dfba3f363380660afebf0d174246469e85ef493057e1b98f1b6c9fb628bc89df44ac72fdee4dc7ff34b9239e2f9e41640eb8149811e469a20e026e7159e95d80e0e76cb8f24a654b40af066034383c5de256cd7086bd9e8e861dc660cf3b7f959392b603d1a07529c22c84bd92dd283ce60dce6ee8725a1e03b7cb7893491602bdef5353641dc5760a83855b7c811088f10beddca51131c53f5a38c0f3994895193a6c76efb996fc023b129968dd1521a1810086645c02b5ea2709487db00ffc43effda0f5527b3c6d8920f543c3e09d55ef64f302175d8478a66abf2e5e75d42efd1283b5bc966034dd9824c33b9b53dd094c4abe8d023b50b006d74856e9ca75842aa2d3850ed204ac378c640b1fa3b6a6005517567ffe18fc9e10a9b814e5d2abbe32695d02bac10330ef73bb0497788d58b152e711e7173fe4932d39f609318d21734dec0231599e4ba5066069f210c2c696d693f994275f59f9dbd1b03c60c64df9d83aa4a9a05570bc9936ee24128e4edf30082d92765fe49fd34bba8a278a81100ab4c65b813c507e431be17433232b17c11ce0f7749c8b5c68456d329965b3a48c9696cefee951c293819de032e0b4dfb76a652939693488f5ba98b2d063f57291c62e4381c77ac4698acf0bf2a0f7d70e19b1c04d387d0e4601f57645a153b5c2cc5f77529cd8f88a69679690b5ca9c37e53e1785b4888311d0dd0c29ee7e4b76ec606fb204261c690a0fad3b290a605e16003d6103f2c615da785781629dadb824a6b14517be5c510667cceb164f7fda84b775e341fe4f3dd7287ba21e784c54b2d6b87597
  | 22=>0x6e87ae9dc31fd889f5b31233044a4cfac3d15bff397a1500ea87f0daf8406135039872360a21c5383398dc468914cb88b9886f57df2cdaf2d4686ddc44f655b1f569e21bff75edd8a6aa8b24e2febf7bffa1a8ca28a3baa66a6e2972ace9f56c506a3e409a4100a52473c349eb3f52a33b93c2a5777abc31a315a8d51c38b5ff4deb4d34a9ad15634424a425dcf10a5efdd9d767d362b0a70170004dc09ab9fc7c75f8371b9cf78ff89a7a404179fa7f0f9191abbfc97a53eabbb8d69f9d8a4006d3438c737888889b71f7c5958b8f4f5262c11c6f4a684dbe2b6ac163f436f1fcfd07bf7d532a35f8b727a92b7c308cd9e6aa82accaf51ebaed1621037e9818b4767905f72d368cb2d36388e549dbfb272938e0a597e252864a5ef82b05cfcf00f492934be332c6c6341611f40eaac865956a77587fe841164a95102e01ad9386e7de510afe5ca080beef1f1376c7b4ef24ba15c3c91ad65dc439141239da45450a4c64bcb64d471b88a8cec64fbcb47916b099b0773bc9af4bdd95f92e9e4114b951bec287cabb4902d77574e9e91b9cc500374c2219d3b2ab66d1d40129db174c061d3e3f8ab2ef277d8748c529c203af8ceca26c358612441ee3a131f01f15e043591ce634d84cc62a1daa95c9128e45a72ecf1645fef7ce2a5c4cafaad7146dd6fd73eab8e7a67330ed188e710753481e22de7549fcb8bc72e91f9f5170c52b7c502f3dcd653a7fae36904094a8a30a977466923986d71fea1ace4f30b5cc15f589ce5c85c39ebf5102adde49d7ad9bcdd40aa70272b6bcdc1adfc65e666e8d82be591c97f1804c1c187a7d1faf115ed4071c7b31b208c3f08c4dce582be0b2cf7760cb67ef3551fbe6f10ed6b57353133a00e0a126035d9e8b0236574e445e18aeffd32a60cf5f36df4f38406f73072ca01e7be0e2fccce357c8fd1ec2ac6cdc76d7b9a8f476d21c9b69b8c5c10ad037053d990e0a234567875d8c5cdddb50bfbee7d058d6cff41e23f63dcbf5f062b1e4bf307d764948df79eff3430ab91d6ccd7507ee113b86e16beba23421b675139e59bb8acd09c3442f0007c6ea72121a66cd8c00f88a60b4d8bde137ce2a700484289377c932e3fc1c02c00b26072185a38f9ffa3e86b80383ff08956461f0a2d810a23edb811b2626cc81d841ad40d8e8e092d424de14c62d702f40755c238708d16ea0d22a675f245c1f0598461d0d62c0c10cca1903fd2c42de639db0059aa97b672bfccd328c858be1cc58e62194408b96527ffbf5c054b02b2890fc330a1c59e7c650ee68ccc12c5a9d6d0181620d59d44919b7fa5701334d9edc20c4fbbf043c23de4b34bb5a7e12f6538884f6b6414c2a8325dd01f31ad39f75306d7cd8a5f94f0731bc940c62910a1605e6ca604205e529e0c9d707358b38a29234763b6285b82d030e472531707dc0
  | 23=>0xb1e86c3c3d4cb47d069b701c1eb86706356fd908dac26b11a4721b443292d97785b3ee05abec4b621814293fd9d00f8416736500e5b5112f6342c1bd41a64c283d60a53768db5e08e65392354dd25b658f75211550724f33fe84adf499b55da026df0f045651218056374b527899a06d4c3901d1c3fc313ce2b3bdfe1fc251d910d95618580e5f983eb4e07e5c16d5805edc2669e3e2de01d5d0967df05133ce1e518c3fa14e23b74de18191f3484977d99dacb739573ee681a8ba3a3e15b7559fcbfa7d2f901eacaf7860b0ffc84cf933c0ad38a656822d7ffdc7e689a9a6e4db540b6d45c9d7da63dd8a868bb97eb251ddf98c033a23ab30bc02f9d52d161fd8d9ebf98658331e3aeea8bf82ec1f3a58d6a916fdee4d3f098b3ac6c95c44710dc37e8f346264b05074f162366b98f32882ae08a90753782eda36328ed0d9d31aadb6f470b345f65483a7f695858d61a217ae42c6585973efa8530e023b0d28695249bcbe7931e086416da6349ca643f8c650e14c0d6283716827e775d1be1b6125d8f3b8143cfe8da28743895026c5d5bb385f5e7cb3ca231ef6350714c6e5ea5ad69b8f08af4458023e7de47fcb733d5283faae45b97b1955d995bc554c21aa911f5ac879a1ef96ea506d004116107f7029a41e15431bb1d9b63a018bffe7d1e632604b0b31a32bf9ec724259e55ea43aaff5422710e2ea4943e0659aa43d593c8c600816c15fcbbd158e16b9d68c350ffe2b0bc2e6de6234a7597c5ea0e46b6bb898190ee9daeef5d3ddade4adfecda75c507447469aba7190bc32eadd8a0858d8d899c0fc0af937a77ddfb332b7181ae44e742e0bbabcbadb985308d19eeb390165753d2fec045e3d8a7739e7396aa34e68060c11e94b13facad49e7fe456ed36ac89e8c5a9859c95f9ca04070b3d6188fc0ec7cb34c19c1908cb0fbace5c9b13b4efe6d04fb5e0f6c02ecf59f7380fea3b6db615fd360047a5fd01615e0bff2b053ceb0f1439b0f2b671074b74d9972e086bdd473bed9c58a9550e88eed6256eebb36d6bf1bae3e080a0c30bcc61611b462893335af4b8e816396a56b520665860b886b04360d93475f18202a131dec10afe86e5de823da0798c2bb62fdbd93871f5a91ecae0b4c98c36dd005ef7423da4b024c5be14a79d60770a0e184d64adfc5e7dd559346ababd23bc1d18737145a35c84e06c4cc044cab149b0585e01532c076c474d61604e7e0ecca6f0237977c514af6bb8b8a18f494c7861bf20e84350e4bc023fc1ca818efffd0e0a42287fbaacd98a12bf5646f0c800378111bc8626cf96f2a792c56f43775fe652d7256e3a5d228fe5b059939268a756081e61c45c089fb84dce4a1b731ba815a59e448d784261d1e63b11870787cba6425f8cd6213aa5d3475fd0f7bd8d2d8fe4e9d3daeecadf9ae183bce968e633c33c
  | 24=>0x30ac4f1b465af9f45048f3afd31276034e1de08fa2fdab56e7355418909bc2f0c4231c978dad6383e0d13cd889a44913f8c69a676cec9d04c80bf586969a6ca6caba776f883fe1fa862a63aeec61805f7bd14e4ebf9692e4e3e9c3ee4d412b89712f638847a4085f0691c8aa20ed5e7a73581d3ecdbb5518d7796d1a01fbf735794974d96599ba250e487624643aece116a8cd71f70b21fa88df7c37f3a4013af61b007f6ec790b05d309afc44a1b6c14b613d683c47a985be52feb4b8ed469196f50a8c62f2803727b0b6ecdd01f2f7caed1aca6eedf662d70825a9e176a9c98aaa7f5d87ff5c536d552058f59a4f02836921d9b35feae36d236a434a987de1623132e20153cdb1a758e9254d29dbd2e2f56d9fe829d35c44b6022763ba715da6fef4fb8ccd41514a8630c08de0f3c88cd3f2e1014b6e46e7128876af64ccf87927a19975d48afac0e1d16cacdef04d20fc0321a35f5ac3490f7710489cf50a988c0d53fb0b79f123fe5f2128df1adb6f5707b7380fcde9d748816e3f1df901349e3554a36a5411d150cc8d45abd2942a210bb16bfc7e9061d6896160e132a0530d90702c7e20e8ae58b970abe7dd458c3c64d1cdfeaa11b6250f3cd36aa388bc486e9601f96b01994b012e2ad13bbfe30710f0ee5b68d12c4730c3ab6ad30c964838233f4b72ea1dc0c5996249747cae64a752393035bab6d6c37433c114213d68750d7092ef631f9ba2c8696f45a90afd1a8af75f4a74fc84a2cc55c1405f1b558a0754fc4b2f56d24ab642310731ce8b68fcc36117381aff8f2045b131df6c95f421f9e985135287939a64e2b4ef2fee3ba9ba1d640764e86af9bec0ca885843c77fa544337d57bd0b8c356334ed68287d5fedfb96ff24746ef68429577843abea7e967c22525443e8072f112429286a71ec23860cf69365b997cef349938fc5d4f8a77ac1a9ed41971c7fcea85a60396fc6fa5b03422fc79976548cdd73d7f8afc211257f35093e2a40b606c0432d822b590c10cb31634607dc2765b41d235000511646e4827f8f0f23527acebd9c588c3c0578dcaa01aeca0ad3876b1587a2355a58741e0a83f24c900f09aea7134cf663b2a0047cd083bcf74066cdf2b065bca79928798b310ce12c7305a50da9d52c60216cb70adf19317bd090311e1d8fe13ad75ed4917d1ac8d45ca2d5b8af310176172de6ee9912b35b4c2330cf47513664dde8026bac6c5ee8ba0505e1a04d94993b2ad9b781f2682915c53b084e6d6c79e87a1540606dfd70901c1b0d9669be424484e97dac3938bad61ac9c96b22c17938a66b4599c489807c1fe4598a206986d4db8d1e5741308054a0852afe1b2333d449b7b2aee92aa362f0a34dcddee3de468a08047ddf6db00e4d0782c63d2177a8647ebf939d85aad5b2e92c04fd65854e8a36ab2afe679a7890adc3
  | 25=>0xc79812d4516986df1d4138321e9b5ce8ce73a0bdb27a5e9e8dfc9bab8ed80e595a1b84d22dbcdabd05ae2b1011ffbc6deda250783a636750f1ac6e375b257a67bfa4ce0cb45a06cf71a2f831720f0983873553b7183a0bf52a16c4db34bada57ac1696b068d15424f0335f8f7c949a7ead990b1952edc6a34fda7e413bf8e7135e1809d92ea6511f472818cb0af93e390254fe66f9a7438e75bc2f0b5400d3e14b937f295a60a15f7f89626f411c9599f21d230479a9b65df46ad74de83a2f37e23a1d4d39a8bb4eae0f79646ba78831789fbce2c4e9ff9d59f73eecbc18da39b28ed21345dfe4bf1a6708950d2950e055f27028e2088269c813011c04ddbeeaf244248d9f187992ad3e8fbdf48cff52c72ccc177f7f399c046284d9660002288131c12cdfb66fc7a0290b61d3ef3db80fe633fe8019e63807b7c0a061bf36d57c24182cf41c42c5dc890e834e7fcc718a9312238a277ab00cf01d09827342ac80da2de478e786d2a4cec75be7bf1a9952b26a4f062be1492289a00e045ceec12120f48f1909bb9f712093b54fc41b7b7001be8dd9c3928b3cd90dfb4d7386fb4a8fd94e87fe631e0e2fa01f228984378c134b1872de5136af42284c7f4ef985b71051d73d38d3f8b92ba2da70c8146ab96cb539206a42a9e63c36c6202aebef805afce51ca4dad69641d3a74b2ed6e4e3295df7366f24007bd22a09efc3168c1a20a09041727f8109d2dca48bc7bfbd5840a16b08b610b053170ade19b3666788e12eb0cce34075661ba2eaef0fa2560231e23170912e222c7d3de42df4cdb384fd21d460621825cc015c6cc2b533d95105b3cdd8710cfdd75225f621aae945bd1fbd8267be82c9a3fbc22dc741efe5ebb86fc6e92e2adb0583ddd65152f31cf8f72fd687aba41d7891f01756a931dc775dccc78dc7a50681fbbbb55af9f0d5134fbf0b2a56587730e0f058b84152e7f6202d8d2716e733dfb7d951e49996fe11216e25df5482db02c2e1e3f1dbedab93e23155237d3bb3112924bd15153550f5060c7af6494c94db92f96885016ff4f78d3e71be3bbe616abcf66796e63986274b680976c890dd1e62e4d91dd59a60e162e1026fbf25d6eaa6bbfd8d161d13aeea8b6c70f14869427867a07a0bc8fcd25130f8ff617c7233d7ec70f6c249fe4bcdf1ef0db5ea8b701fa247b952580defe8dee6c904a2d86d2cd7e1cd58080238b3eaf190bf2618c089a2ff8630763fe6d10d4e40080d1b87785703dba1dfc3aa39faa9a3eb58c19e132165c60779521c24aa06ca3569bef41872b054138a1a726fcbd9f87508f087dbd3290755568d9b8dc7a40e6badc1cf73dccd429aaa38a90f012cf88530a8e40873273728170d49142e4e0ae3126679b4778458002408703e1ba8d9a53128526616917cb3734150fc03141c207b9154306ad383068d83
  | 26=>0x2faa936b145d8973230153363523812df1c719fb846b36fdfa0c70ac0b7a34d7bf5690b56ff43efc79879a6d416a0e1a17c65084a0e4b5a27d9f84ef8cfaf44d46d32897eb7223dcf47dd3e1351cb44af7354cea3c6cb5daed381e974a3ca8bccc4f86f312d4bd54bb4cbd11f8064bdef153da5ce8796255c0a88f244eebe3731fdafde2bb66712523eed753947676880f2e885faad9a442fe827247d6fb937924ff5c9d6b11b78149062964099a6f9993eb8c6b8b934425c69a2c9c07266d308d6fc122d6dff53d44c35289755142c0bb6e4643857b82da20e237528e3cd187e1cb50e292811dd8179bbfba38072fe3e9b2fa9efffcf8dc7adabb44d21cec1c2cb767174091c094a1942a1c8d3c8884d9415f62c05fabd5c81f18dc8b52cc29e33e6d95489c39fb7ba3c5297d717b42cc55aa46d9cb93ed466a2e8418628127e6dcd1e19a5d2adf63d19ad3cd392580be8750c1f6545666ea8c5f46c965a4364f6b81e18b60d772baada7e80d88338d5e9f96399b1dd5f5dda0742a943a84a6c94cae5cff3636bcdae6a6f761f8d195cc84b6a752d4eed6f4020d21d86671b201d3d5c9604c079b273b4f2462c391ea6899d960de31d8f7e6bc1f8a5cad15e0e84a59c916cac85a89bc90c05d12d3f82b52521051454616971cd9fdbc52d7f9801655b32318fae6cc5e7a8c685a2ea83b697e3f1c44b4480db04e7509ec1d0ac8346cf302e3ae4d71ed9d6b2b9af144f8f57065038b21af7827b3603f12fdf456a65e850509dc2e2a0bdaf9b429e326faaa7e198f1101874af8c218c4ebf6699f826f5b6b955cbaeef76e97b86a8135f98b5876a06c5c137bfdbfb7188b5104c250b9c87927d3d812be3a27b3f901ade60d2ac2f7a8e03e6f83fcc7b428d005347b6bdb72df5614ecc120ec05ca04cdf3d6e90d3a238804bcaf00cb710403c17904347c4a6868dc0b9b9f5ae8521682dc44b9ba284fcb9845e6b84f18e116ad2d67a766d77336cf77790f16c488cb90bc64bdbd56770bdb2088b46d81e0e0c9c13e2fb70262dc39f54aac7c6d990ae406c382fd77115ed123ec48ea5eaf297afa635892653afa21fc6500676cdc5ced185322b7db43a38c3f7bec1f9d796ec1d5a34d1293c5ea3cc814a37ffdece217a2ec1e7a4cff6d579ee9505f285c9b4f250b03f18e5dc49c86f5c2af271b3be0ae9f41fc4f7d211065d4f662131b9c2fa69f2e1864c31f13c7f91b90e257f8f0ab11837ef0d2d8aabc14b3eeedb45ac18016c1e03c520cdf236e64574a50b87466c2c8bb569367302394ad32f7cd4733fb9f43f359566ee6a4704135e659d4f8859d73f8a91f9a44560f9420753e7a1b036b437fea810c0ce5f8916e0b45e734427e97c6273d5a8f2b2c345363cdbd40d32479e2cd03288181c44dc6ab2a2e9dc69117d95fc4addb829e9ed1cd00b1c1
  | 27=>0x21223ce3c8caad4cae87941fbdf8a6a746a4e753fab434acbd52332f291c37c1ea0e05044099634955972ed97657f12b5028bf0bfeaff198e576315e78add4049e3673f8076ed25b83f9d7cf1b126a99e65fdde854183977d4814ca34b04f1418a5b911e5a43ff896672f00121a874dc593e36d0a5300bcb84da88dc9a250b627133aa368a8fa7b9cd972df0ba6b8696dddd6f6ee569155bfa0f4d267e882c56ddb2659757665cd54881f3f410496d076d57625fb4e6c7f02fae78acb422c454bf4a540c637d03ed4ef3c42816b3aadec8e16c7a9fb37f3f395f71592e81cd1635cf0f848a27cb3f488b0232d9661f3fdee9f12badcf730bcaf3fff7ab51958fc9768938ac021b64145514bad0351b1da790367fe1f1c6136004ca321315a5abf7b1727f919982e41a43aac0b77d2d8b92d5da6c582336441f863698860c8528b65efc1d52dd0737ea337587fd6dd007fecadbbea477b32fd7ea273836f9f0c7988a7be87a6b13e74b039504e4e4fae2dc8a1f9d98f5992384996ed3ba0454aad1c726cadf7ef00198c094005da38ce45b79f2981ded916352915ded81e111a7d132da760b7640760930293510efee87de276013589393cc6f77495388e8183b89cd73257420ad68823f6f9b4d5e1f8f6178fe73148f777a328e7ad3f2641cd010bca931706090c466c7980027dd5ab71a4d3ad1fc649b978cee5836ca7283fcfb8c751e2dd92620d5b291d30a7442df7b57c1dc2335320189bbed60166f01e1eb56e2390bf23b510a4dbd4d6e62c54dd2286a8b5b2eca68057f69cc09622750fb6946eed23b89bf3b57742fc5bd4935df31eafcab56904ad41b57c6faf72a289e605d061b1691045d14bfb60c138ba54ced6c864842b88fe1f73b6e2df443dc578b1e73d49e9d88e1ab5c1731df2bc6d5fc0158971950c2c169faf4db13e8ff835b8a22e9243862019ff4fd8ebb8cd1c3bf01f280cf78bab61652f3501581a87f9c35247dcf54f197afcc22c01c0919f9b1eb9d8857e01e7a5088da84fe3d6254b976631df2115cda184684f3cefb1c70c12e8e1d4b986d8849f43c0c48675c2f9626c5e00a77ea11e7c9324b0497273879454aa9185a3615e6b078089eeec624e00097e9994664ea7cea95ff30af994511c23eb8c88d122b1f56fce87352fa64f3b27da41fdbe2230bffc8753ff9e953f13ebcf001ea36ef1ea3e0ecba85d9f0ef19d66b2b65510bcdae8067666a76cac0bb9e2f82afae1322ae471f9cb113c7ba7497063f312c9e45f85760737148eccba70174c5360f3e8dc7cc3c6e9bcbed85c8835545c6e44bad01c4175dfd2c005a4fb80d575f8f057c9af67592f1d995557f6e4c0ff3822c902ee4bc36b26f04e84ae0e6ee6abd0fe544944d02e6fe8c34993f78bed5e373d16cda822ca7de06fcad5fd839250f2a9db5a580132eba
  | 28=>0x293031c90c60c542e87a58025dff4d5877fdac02fe4a13e984cddf01cc10ef5ee4fac518024c617c9e16174d8049f2533077d5fa8cdcec30833cf920957ddb98320872558cc26708d243d5a3f2470a193ee485d31e2a6bc11df9c5379b4f0238cf4c4684242fea0b937bf89b7ad3892fa11055c67954ccf276617cf9b4b032ed19984f018b570051ea0a079c9f20b7f15b5ef0f5d3ee4d8eaa3b3bbf15ca5271f6dfb3dd26c80ece5f721edd2b6d5cb77ae2ee71a79a6d5d58aaaeb61a0dfa8019061e61fbf7c550f79b267ad675e542e35f843546db2e62c51484b0f0a5450281b6fe6c27606d9df965d424fc916c7ca664167f8a34bbebf94d680714492085fd7c74760b83361dc95d8f27db5786da837ae532845ea420a7c0165869aaf9f7304901d8c0695721f89177696dd75fa21916078d6ffc0821c838738e317902bc98371a3ca25a5d153e8f58569d8aa481d6419da56979ea69a6012d697d9d86416312a12d753c3b6e0f1690d41de0d3dba7c61cb61557c522add4816ab63987dab1848e0217eb9e3a10c5a1b63f7a47c1f86a382d2bcdb9abd0158f0884c52a527153b143767ea2d3baabd28803577cb00a7f4fe2e2c44ae60be9d1bd7351d9f4fc1ee843387c6f48d9edd742624ebd74e03b7fc9549c472f07a7cfacc0b2b1e20639cd7bae03345e913bd1e36f4e4f1ff2bd146a4c8459befaf629620d01f1c7a107fcb75a761fdcfb854ea70e7ae32f56402f8653c99fdcb4328d09f399cf603314f172d35f12ab4c05bb30ee74ffee47b2184da1db4cb3ca8c0ec75da05834da1b1f58fcfe5cea8961c378168f6809bfa867c24f7b9eed8746d64f8f2d2e33c7a911114c394cacf0df752610d5638e1e8c0156b1d2197721a1fb2a2c0a65c1b11055d99f4aa2c047c1d825921338cb613db5ab0f1ab767cbef25975aebcf6dc49c0332fcbdab0efd1ce4b5577470a73f41644961f0bf1fd40bf5ec336f1dd87bf3b9c3eee384e2a0423939182a522edc798e6b388a6c57a7ecf536f5ccecde5e577819ea576ca66e2ae3f2c0d15465b99f13ec20212cb2bba3ccb8ca55f9d2370b4c5e442af53a88342f2ee0f4352d24fcf494790704701624e2dd965dcd6932d31026287415ebf72a302938b9a8d3ec409524dd03974c7d9c75c15cfba3450ea57a8a81e6c0889892fde5a08cdd2c6c1219f8d3ce3fec681c1967ae6510feea2706c7b2c8139b88170cf7ede4eb4b8a20529c45d017d6a951710d16d0e350ca0dbc8269f2ff054a336e881fb894a8f73df4beceae3b393582cfbd1a6ab14e9c42db2f94d0b920d4d7165ff810a076b0f38b6a2f716471e307b77281e424f00c23d4357d60d49c264cb52f6b682ca50c1b05315b04212ba7d984e9bc0c9ff9f9078abbad50deb73d8657299c5966b3699197d8e6cc305b1ba24d3ed153fcaf
  | 29=>0x69f9e9c5d68c104ec300c02f6671801111ee8444c60bea9710f07bc22d8f7bea655ebed4fe1a714fb0a0a806a8b176406cd0036d187a281ae1c3a5a0fa2b595432a48d0f149f8b4aa97dfdbc55ca06e6f9eb832f9271bffab5b5913a153bad2a710c43b53e3048fdc7d76feffadd2419e092d06a1420356299017376f5e23adecacd990f9084f985b9f1f168a4f1c4b36863f1aae91bf9b019ed92bd5f390139cf4bf06e8f97fb37e34ea44b08ffcaf9b377bf74edcbbe559a6e26105c55398bf11b992b53de60f33cf267f9ddac08fd69ee6dd8c3898aebcded1b2ff63c5dfd76d78c454e1b7e3f9d218cb696bd2d4a5913683e7a168ca39bce67cdd159c27883fd5be4e63f2896041e21388960d0e52268f57e04088816e6ddaf02ee11eb661daf33952497a3723f7db76378bca21f7e7662bb0640506a4b3089cedb9ea4ca6a272e449a717abc351c613d274c95736f62eba55e455284d438eb82d1fb22cbc0a45d059db578cbdf64790f00dd924cfa524ddd7fe5d771c1c3421168e549118e4ce61d1f74727c2bafa9a20a042706b8f98b1cc72b0b0fe228689cbf7f0284578958b726d378ac9cfa68aa2e0b6c60b97d15b4f705bbb2b20cc02754fbb8c5b555c4cdccdda8b36e32d641c15d53549a7c86544c268618e58f2d6fb187d53945f93350dc428ef3b17db559fbb557733aedda328c35401e6f0492b0f55ce673e558f6f3433ef385b5be345e1d4fd1b1cbd5a427160ac08a9d59b349e04fd6ffa84b0f839153c9e6452ac15e990fc06d262a1ad0c3d4bb9477a083e0dd4228443c7a061fa83475c93b1eb0ef606abed0837db66b1b4963a274ec48ef97477972e1677b0686871af637109ff09e25f5a603fa0d0f10f6d137e7502f54c3c58fab00c7b0cc359f8f5695ee6503b9c2cd1e4a94415f3465de5ad3329a78571febfbed0e5b2a3fe35da4cb11f1dc2e919ec28a5dcb7683d4e0e1360f8733b3a40c936660c387b746c5be035f314e89c9c5860f9f2bd6c7a3fa14e785c262143fc2468025c2a104681232ed991855571a0774064d0437da39e1ec0b17b3dafa0c068d0f5a3fd256d33fb6b34db13bddd9ac8e062f80f08092d260ef2c74baeb12db5dad173cf546a5bbaf19cae3229da43f231442916d3b1249889c5bbd057a92ef67a0ac452c4ad800d066cf430416b9e49196218ecabf0e2c2f560fe45fe63a756b54ded58ff4c24215c258b8afdf8bdfb2fe9a837d079eadb7df26b786f540fef80b11742bb3f65a61cf84b9b793fd8fcb28fcc652501e47e4cf16b2830c552a580557758c399904f28d78f8143fa66139292021ed9cbcdda3ea4d090582b49e15356f3eb5e1f51ed504708fb7ff7c3d26446b8d8d8e89b3845775ea9d0ff2dbc7bed537a3a872cefff11ecbd8192eb04bbe7a68cbe3d4f319ea7a54a703e19536
  | 30=>0xd813e2faffaa4ea30a0873c8e247e956557b516b2eb81c625dd8bb984e8f8a3445d3bf8402286d3d71e4292d6efb84ed90cd8d017d62b056d16b2ce117838dcecf8d558fddc3ae08eda5d93cd4f1e47589ae7672e8e454134f3fbdba59d77fabc972366d6c51e3c162265dc11f0112ade7883c5a6dc29a3ddf0fd079aed1863080a834515d645cec4c0de740e4cf5467a616545c7aaccbc37cecd11b89b9e7071fad98df2739684a0b955c34a750de9ce8e32a1aab56cecc5b29ccbcee0de2d2b14c5c5f901cf4e74919cb5a4856b4d0443fd1168273d9ad2723cf0a5c3f4de69cf96f86e74c9df3971cee7e47cd71e0754b68a6b8afa29f5af390abd6b2e458ffa479bcfbd9893b9948674f8e8d299d0decbe269d224f3685b49433ed426292f75a5710fc0d69ebebafb6972cb50f5262a689281d601f2a2c44e814a5929702f3ab811412f687677cf3e6b1add87d1818076662a846b4b8512c9025532ece7a00c026e1dad67f5ad72d5ece42d22e4679bde8a63ea97d3526a308b231f75eb0f07d08a6de6ccce5953d231a97fc0351678afe4d79af918189d9e45520aefccde7de2cfe8d045ea19d8fdd069b1565926e5bde27193045e4458fd9aa2c4f553bbfe9723d2b08ff7b46ab2f01a9f63188052e3b276fae748ac20e23cae972d812e174d7258d04ba0469d7be40fd8ff63bfb830350fe8867307fde65597c40d0839eec16e489628d6bfc75acc4198c9c7e48bec62a2b7e53cdd7716fdaba4a4a2a6509ce97ab36311d2571fa9a81af3c5f0c02e4b3cbe6dcf84ee852641970bd2c89acf277b4a7ef330a8b9390a034734fe35d6a18c4db6413bb402128e550a49717c8b02f36aec10a6cf4ffba4339a7b74ec9038073a0c831cf224f548cc9f2e04b053e2d3c124dc2dcf8728235e55cfac14c10bd26e94bb0281c3bb0d284030639bdafe975e57d50b375c4b9fd13f91c5d67845ecf00988ceeac595144a95a44a875e44b3a8f97985362089e7ca7ca8b7f6f8a0746e876f1f63ec253b58cc75c00fc7ddbe30148091a1af13f9c752443070fd02592ae58bd6162137e6f4df35832e0cb900f6c02a7715c85badcad42d2688b88fc050b276ffe01f8680805a0f73131e6eef73eccbd4c2e83d4cd409468372e5e8156012d0bd981db3df7601bcad0c47ca9beca3002548714467407d7d768c656bdec0b58c3433f8df069a783f44df45419840d771348c5cfd8f47236ba62208ab51f3df229cb1276cbe7e87d6c7988ac82a0dca60bfccc55e862a7f527113e32159d3e772951e89e391432b030177d51cd3365de03eeead3d6cb7ba71bef3fbe51597454e4527ec5172d64bca3cae025866259ca40c65006f1ddd8c1bf021ae10a5a68b66feb1f5acd84122d189f440501bd9b11ca5832c1626f98f8b44473d53c55b64365e181a9aef4a190ac
  | 31=>0x83bc6f20904d63b606a20e72128ea80fd67475585920a492e83422198431889bf276b78c93bb8e52ce08be4221d03af11dba0dc7c3cfd9af5ede3efd5effe61e4cbcffc31b7d430738937716c05bf0276fe8b870ea7896f952097c96425c0476252213757a96d9044ea9d8cccc9c72cacdf33098c1cd9acd668fc58b14f80411193c8c9a4a74d3e0379dfccd68c104a70e9c47f85cb8546b7245dc953da6c3729768f4d395e0d99820491a60981060a66108e4542810ed4c1ae633805538454341d1048d8a350cf8aaeddf6f4e3b411ef1f0bc258947012bc190d39f890713849095c6e1678a0385179f2bf765a74660a62efc015ddab5ba3b358a5f1d572bd704f856dfb60391d3d99eae01fd4cea6d05373147e41c7af986bcafbb8cba14f33278ebbca8002807baba90a94ca035241953aca49620abe6426f9331466b0d9551e596541091ac6b90815cc52ed6b60697cc61a692abe53341a82501cfd026f184f54832418a215d8468d3edb3f8195d76b5e9a8916997cfab84f23d9c7d332cc40afc33bddeb4df746e7ada8bbd19a8f3ef39b13ddfc679551c4083a09fa6db183c66f6ead72486b007d985ed54a31c825074b75a0dd7c52624739e1091c464698dc04d7524d4a783dea41864e702b2f220f154f2823323fddc66383fdbe82cd4ab53c016b2190424f6e7b7d73fca3f595df746ec3d25eefd8338ae1ed76b9d05aa44c117cf36ac728d990713d327b955b20044c6f5bfbfc6ade69db6a6e634b1301d149aa7eb3e6efedd657da114bb02d9d8983b06003a66a5bb2f72a021375f9e7cf7e5a12afb366b05b3731e80982083c32c2e526d5a199ef43ad9c8bce4ab5e3ee428228e3151884cdc754178ddee1b95d84f02ad9bbc678a2a81f13e3a0fa7809d8f29536931c77c46e76a791fa2d4d8c2dbe96318c2256675d0c5996d1f3a24b80ea8d3114df9151006edc9b73eb09b57df37ad24efe118fab625cedb30756182c5fc4965ba0c911bd4a8945ce47e70b73c34dd2692cf30bfe3571173fb265a518001d33158815c9cabd1e80416531dbdec7433e950011fc6287c3bfcbffa0ed10c6fc4c424d237e47e5f58d31654164909e5c1420ae3f57adb0cc926a0bd65f33f2160a3f63584556c33099f7be7960563334a6ef07f9b6a041ed510ee9763b893ce967ab61480c0a35cedb3aa01e15bcdf5948254bc69846048abcd93f831967dbfe0a65f8fbfb5ccb337556e1c433d3ae1fdfd568f7710f24522494170f678b44e69ae2b5dd338b67b323ff711413ae0ccede1aa3f3db23a4a6f46e3b25d25ced6d11229b0c21bab7590bdbadcf17a0d9dc89be982a955d1e4bf65cd48dd17fa5e0a56b9ced69e50f6402c4684d880f063ced68119fdbeac2a8e430c056b567e3ecf047e5273394794640cfed5b11dffaab084899ac31e66ca2821
  | 32=>0xebe6e5e15e5e1b8887f601a07a6e8970fd7f7a105af17fbbd76b30ef998a14de4f84b9d83c723e6965c4cd6b726d81ba0faab61b00d6b663eba58aa77ebb051feb7c4abd0cf3e1bbfbedb37313713c5cdcf6234610caa339c86a208e9f3388550cf32de7c0b41813ed2cc4b4d221136ba27bb3439daabf910adddc65771cc7d5f79197bec023da89c6247538f9882dba8656f768f36de661de10f1359460c2c0bf207bf3682866bc190470dc62cf8839ba1a73f4fbfb2e76f82f072b4e5f6f308a48ad5a8d0e89c8a880ab70ee090ba11613c6132e836e1273aa7283f581fe721dd67da7cc85a1472de6a4f3fc05b1a0e8eb1d3342b17164cf0065864c5b6c3b0359a1f83156d76ecf3ca56a724d9af36b8a39cbd06251f07e9a08fe858e265ab0d954ff6983b35c230988a19e342d2ea4667cc19c7f4707b10947023e46c2c071135b9d1f94bcc780de4f35c41055ff2107170c192f6a7c3a195a0cf2b2cecb1418101691129044ecfd6d19d3c9aa20347d264f2bc81345f9c108c8b69abeda1af12dfd8ba360c80de800a2afa040114937cf8750af161134def8f7edf49af69aa1a2b4b83863c219ae421ac12dac0743cfc9ce80aa4baf0b30ec0facbe9c605d6a87eac96f0a7b313781d21a85811d1304694679ef37979f127b9a72aede8c8472af7eda9a6e3981d4f81ca2f9ca88d617cd4fa6376b10da0331b177907b03bd31a7cff5f0b9b53011d37a00fa7e7a64ca6d252eb55a71798528b849c237ab8fee1718c35f8b8e39dd1b19daf8e977272e08da70b03b842bb25f86e0f674276861011278efdb0dc9f2e496b7f7777d8e8d9a81ea73d2f5374b845127ec8c1333d0e0288d59de8c89c93afe1fe5f4da493cfb48849a8c238a2cfb680b7ab92961aabb497167cf5bd563228a25d0933f447418c70cfe1c4d61b17f9fcb116cdfd2d9a1cf931225b24213d0ef6bf938c6b573d92e4ccab944ad5cb73d5892bffde947530b984f25f6768dfd98bab7a1aa74dae840961e458da51c9f1c75c964726545a7918730dd4004e3ae9e9cc057038624092862780ff8114dd0fa62dc954d59f7447d93432cd3476203f879931d96ab63e6be571d4d94e7c51712baf0a9a5b403945773171b019cfcb0dc6e640a8b397e0afa7bf21cc90d2283e6371942bcd744279c6d05b05a58018e6e2eaf4e77af79e8d0e6f9126b04cdc60a95f2c17101e9b033c801e2df34831e5d2ca08f68b2b640b8e2878f08e6fe104682218d34534bc12b398c651efbfd05b09d0ba325793d6b3e69751193b4f93e4aac889c900fd42d9ef782bb0e2e9cfda4544f391524ceffb042fc0137d29ef7fbca0b991e07382f6cab3a40489d319e855700b889c9622773424f8a29d738afd9c915a6004b978ce3a41e64d51e498a2019eea455e7eea46605f840d4165ddc7f1243f22d
  | 33=>0x7cc768a8a75d04b5575de19f92c535489e8d5ecd81705336d43faa615b21f0f2869085f9147a361ad83b71951caad6918d4aa15db3c91826035239b9df1a381e62734c15b54d86c6c3fb7fc4b5bdb5dc7e7ce92263941ad1bc53f60ded00c0e24ecdbe915b9134adfbebfadddc9ec5687180148230fc02a61e38e8e0bf3a398033c34eb484c2ff096c4ab922cceb4347edb5aba0f91a7e308316188875aaf80ae0585701ebf45b6d874f3593880b7526e0537c75bf242de2c46e2d5dfeca2b112d9fadd92a7ff6a90c44e8afdca93f46c3c6ead33e6d9b303c72e2e2af5e6b0ad536dfadb730e651525a536af75b5a1e7ed69024166c7ac122b8a99fd8f4beddbfef66dcb888a611e1ec8a22fa255a2964a5b7ca6779593924b5a7bda54902ecb18914d6e216fd5af934965618d0cfb4096c6faa6a6322338f4b1c400d824fad9d9a4be81d2df6a70a8132fc71c05007e8e11dbcd512e8645e2b4ff76de82faf31c83ec6cb1dee9869f1d907b0f68b97c46cc5027ef6f0821233d4049460242eed91ace41740d815e9d68c351db87295525205d6da7e6e2feec63d5a5380ff716a3eaa744f150f2b412d8b0d71c1484bf6fa47eb3873dead5a1283722658bd64f994ccec1b6f883546e37d44ee92e6c0fd6b65101c6b994e53aada98c7c67e2de2d681036b35fa7689dddfcd457d9b02bdae895b46d3ea1c8e44934e16b08baa060749d13d1c30405510e3808934f87d977b5809ac1d75871dbd7a6b704b0593f82ee32b88f5125680476d89965d9e74d07c2f82380659ffdf0b8f8efd0a6059943a44c7098dc03eba3acd197e0348bd268999c4ee477fa80a582d9778208b6f2674d5a834ad93c32e6365c02ff0b9c39f6f09b80ac3ba4f3177be1f778983b3a0ac54fbbaadc46a90b11067605e29d8e2df179ab939ba5751d80fa989d4b17e5c0a0802d902eea1a3f94c5b0eb1529f6a8c7535f97dac7070481f583d85c281ab24e9809c6e9d054e54f9a74c3cec6ac65b890bef651c4e5544cea4f1754aef3218191cea5641e5bfe0b233a767efe6eea02a118f22eeed6ae36d153de9aca69704fd4bf4283592ffe91d1813b7140f04ee5591874226ba38875026fd4c1b9e85b204dadbc19617428570c5f0fc68f1b1aef78772dad50f2ee59c9f6ec4c29dc1ae6ccb11f389449352acbcac1df67ea740bff5c2cc5b8746e40a797fe70284b3fee3e8e77656487be1ed68dd4997da423a6133bcb4d6fce3ea21496b7c10a87e37a4e46e518a99a5619f14e5656899c6b079ab0a042b04f8e6f26b9ff2d33f9e4e12aa64ed1f0d69ba96b2d3fc6041340912894a0e045283a25b135894b32c5fe8966393e69dea7b8e8d802c10067458df720afac6f95023046d3a372479b3ad9a637fa4026df5aab74444991fd844a3938734b1a73c8d7a56d704d00eb7c2
  | 34=>0x8bf27e831f58d4d10c9f0cc46732a2ddc07da77c5f7914dea163e92c99dc8ffe49b7ebd11b2178e0d0202525dddad4705211c0a9f173fdd41c920d1f0227823532e4f90f52ef05853a3d01c39ea4ee84bc9c33d6998875abb0985a6d391e6e60e85b599d22036371b8c566947c446662928c0138b66054b6326b21ebc0bd657d404c49b7bac2c846b5a7b8aca97f1b1ff88dea628ee0b7688bca5cfce510f0539b0038e6375df583e3b0c02fdc00860ee8a5260069bbbb68fa3816bd79f7be3b5d1a437bdb32ba12716a0145f8cc2e7df7532d0f39f5d45f9e0c9576ac6ae4d9c5916f942fddce4b11ed9dcf9b7f068306517b8552eca9ebbdf68947a46cf614c64aa0fdb4c5540c950397c2ee6edad6f06fe7d625c30c1e6b5c84ce29b7ae1284f5699cc2f7a7ac4589e964b95271369523282fb0a93b867688de50f04492d8c3026081a2e71bbf871f5cad0df066089006bc513ad47366ffa8fdaa3d0496e935bcb2c8b53d189ee9164dac44f17f5cf123430154b6bdbcab225e2aa9efdff4ea1c2e8d3b3cf460b8a845d8b7e481db1de23512f691e5633278fb3e2fbfc0366af41670c3087e294d7de33f2e255b02b5c42a567dfcdedfad01bc1e2a89235ab951406e22dad2743564d3cd76fa00ddb8cba595cb1ec238d61d344a27ed9feb8348a62d1246a0883a0bbb477e8d36477a291f2fb62f81ffb30db586528bda5ab4a229c75d5763df7d0e2cb56796ead80f07941756f451ed32b04d566fbeaaf7eb6ca1148f47066d4ec6a773d102a9585ff39d3adc9494a9fb74e3ce02f1b386eb9ed28a20f68b51331881f333f93727eb4949d05854d704e6c51e6ae3a25a79b670e7761d09a072d2f2d437e49efaa002635a02d15ffbfbd0383b205d44bc7b3d7ddeb5850e360abae746fd4b8755809cec57648afa05d5ce653c8fda7de88d4eefcbdbb28226e48d1292add1576b5ecc85c9d28f5f5695eeaa9fb1b76abc676e54b87a90224ca334556bde63ffa6430cf697aff1b43ac303368d209e4b1165f1916f08fd560c3c773ba4ffae17e34894356110c3018d193074cc9a0c0cf80a4c5c6193367a81a468457a1dd66fbc05e7b9e234e463e31837ef992f101217e0dc4e828a666b5eef6cceedca32b988a5caeff0a00cc9de0116d11353cec4db01062774def5b8695b897a7242321e3d72102f7b114071f2f18e0908a2a2e8140927868314017c55a820d91b0cce0d285e9120b88c8de2437b85160234c2135800f4616f9abe338d610b15b0f3685b2de049071a7c2e5871499cd3c94f1cb29423c6a929307336ecc4c05319c8f105fcaeff3a34677240d6c9379c84470d98fa039537c2aa20ca057db3ae5affed7dbcae35351ac119cc1d0b5fa94ac109ef83d7362ab909bcc7218491f177b99a81c3fa2a4654fef7103ab9d939ffcfe7616175
  | 35=>0xd8801a85ebcc6378ffbba687bf274a0d19336b671ee04ee0f72e143bc747ed9b2a0df16d99d32fce8c6dad1ad701e7a500b278bad33ffac4d51b1c5418426ca58a5c65ae59fe6e7f8d983e1a4d0a7b8101497f9bbf3fe6547aea7ac12529a53233913ba45b573289f6c81ff05f3b0f852ab3d0847840091d9cc9cb5759c8706e5c08dc300295a005f53110370f06e674ad92ec9b8cb331beda36283531b748c60ccebde2bf66e9522628ffb3a3e501cf12629631e31eb487cb03af261f6580f9c47efd99fc2fa161d90318c177234b19ba9eb73075c4a4acd60539c257f6f4abde2d88f605a6e7fd8751bee7bd0e378dfa3703681bbaa905d6155eb5851fc146fc08b881fc00a3d888c7d1d01c7e10d961a7b845e3b3b00db1be82b8788387ab1deca7637f5c499d9de44c70d83a033595b77f8fbf9587f94747de42f26bc3760aa9e866cc0f4049aca92e7729f22b555139aa070e100407af942f043addf7ca9c8ab21a05c0328f0801de02e1701dacad2d73c689f3758bd02e0a2199fe52971a58328a1ec807120a5832fbd5e464aad28c8b9819319f5048fe005b1b1e66e980f54659902f6e4a7b270aaaaede7b6262e32f364ab13d14772ca90e35bce22d54eed8a7b42e9d0de13c3d34edfa926d19d397f2d036f2ee56b60c43252dc14e7b0a247a39b8d2e8e96299899fc0c38b039edc26128bc9e9a6d5bba91a0e10d059a473d0f790184abebaf012425e234be38d98ec48ed9873910604e6939cb134c0d29776f67585c7f5eeff59793fa5027d8e6a42cb37ccdd3fae2096efb0d094a916655e31d83c5b4b8b9b8c0a3326dd9a1752ef363f1d83ece3397c93766a26500770e11edc95fedcc2750853bcac5a82ad22771ec7683636cb889e2e6bdd054bfee1764351ff24a6991285e2e510ae78ac56e159b64d1c9d0d4acb0532abcd203ad91461cc9273370bae8f8c33b0303871393c1f3e939434be17639f26bc2cd911a733ad45a542cd865b290ec273d72dba9264fa979c0c71054ff6721c0d41302ff12287c27849528f435d197bd34aeb152142108aaa60a108990dfd6214d3953a2087b295cc372dbe55b8fe69cde23101d53772b529cb1405798c8836ca414f36ec1b93f8b0a19001ae97176a6d511b9e9fcadb4fb1616a8f8940fc5650eb550a3109e05acb2663cdea4ef5f97cdff7046264667534f298e76e888ba72405e5e52b8ca5435bbc85cb42865be5e56848d61b906031a8ba375eadac87d8b58769373513c28c2ae1b230f0abf0b46452ebf91bb7ca9bde57606cd2c07aead34ac4205db5ce735dbc2b266a59d20d97f2a10b9e7f092a96937924bfce5e5707e9f205e85c8dbc1f3bca2e0aba941001a7c38ed011b60937f0ccfd6557160e4146a3773b6dceff0c435264a8b6597a09049b0e5b30846fc6101858e3e7ecdb4ab0
  | 36=>0xc09a05603a4764780b605a00c06804a03211404001c0040bc0520b002608809c0a82620480342660703b82a42aa0802f20943604160a40380a20041180683603a20602e01d409c0701f80822623680540ac0880704322aa0a03380020803201b408a0720340003f01e03d81140644740700f02902103502203920584701c04004200800d0194050070cf01220700a20a01702d0150160252470c70b200400b08a0030c109e0a00860470a400900008308502a03602606e04d00509100605d0110020040080100200400801002004008010020040080100400801803008010020040080180380700e01c048090120240480a0140280500b0160300600c0180340680d01a0340680e01c0380780f01e0400801102404c0a01502e05c0b81702e0600c0180340680d81b03a0740e81d03c0780f82004208811022046090120290520b4170310620ec2104909413c2b8590b818442084108234478af174310628c919432c660cf1a23486d0ef1ea3d87e91b8e0f8a44865782837eae7acf76dc72f96f136b38678163b35fd25bfe5812544750884cba48f8452041263d5b3977358431ab2dc529ff262422481e811ac316d5130f0f230b7f079c03c6000076f9c407eeddc17cc993d78d1e3d7ecdf377701a3d7ae5dc57ee9ec276e1dc16ee5c3874e1fc278d5dba72d1fb876e1c3c6d0dc3a74f9abb70e9ac16cc61416ed1ebb7ef1bc07ce9bbc6ee603f76d9fba78e5d357d11d4084e9d4374f5b3b78d1eb46cf5ebe84fddc076f9e386ee1bba80edebc7cfa0b87301c397709bb776f5dba6cf1e3b70ddf3c76edab772f18b476e5db37ce9d4174edbb472edbc176ddab87701cb77715cb962d5ec178f20387709c407ae9bbe70e1b3d76cdabd80f5dba7ae61ba6efdc3f6ae5fbd72cd9396ce5eb777060397701d3772edac37ce5e316eedc346eedd357ed5d3f78c9fb979019b77ad9abd60e5eb784e5c376eedaba6cfdfb682f1e3a74e1ebd6ee60337501cb37b11cbb80f603c7af1e3980d5f3b6ef5dba70f5cb964f1e3b70edabe86f9eb67ae1dbd76ed8bc76f5dbd7711fba70edd417715bbb7ed9f3868d5b3972fdcb88ce20367ef9dbc6ad203a82e214072f5f416ee1d3a86d9ebc6ce5bb172f5ab976f1cb97ef1c3584f5eb97301cba76e1b397ef1d346ee1dbe8af5abf76c1e3e6d09d3970ddac272d9eb774edc367701cb37cf5c3a78dd8b96ce5b387cd1fbb7315c3876e1e427cf5ebb76e99ba74d5f3a7ee1c3b7ad5c3978f22bc82de1bf78d5ab778d9cc17acd93872d1db56ad5cc070d5a3986f633968da5b578e20396ee5bb680d1e3a82ce03b76f5a3b70e1f3872e1cbd6aeddb58ad1bc070e9c3508eaf6a7f4df97ae494985aefdf3
  | _=>0
def pK8:Nat→Nat
  | 0=>0xb4644043753500b6c0d37aeaef4af0da97d897b0605310b274a86d65f731a99dde5124f0013a1bacfc5490be3732e9967de901ffdccb420177adff1013d10d5657a44307c2642c1af240573e2a58a7ad46d43060240e9ad0728586df8f9ff62e627cceddbeda319c92ee0a68d5270ed5867c0ae3e5594894c41d0998da72f0016eaa1eb86ff31df73a46f93e1da98e040603f6f9f17c9477c95db9389d4b046498cc2e2b016af8b6086b624ccc82aa5580ddb99956e444bc2e65cfbe0867e59a3da4601b54ea3013f8a6bccd9be9636e3677d4ee21153f84a182e973295213240695582eaf4942aae4b97fb0c30fe01c47b1f845cbe1cddb0dbdc4ef9207d11304b81869eb8d8166421b5e6166cccded1615c54a0a7e0f67be105266efcbd314289a5402084fb0dfd46980e66fce514b09b8133e0732bb749361376bc4a373b31171840acacfdaf0a5d48e32367b3b14411677b94a39d3fa3f97b6deeb97e5010f9768c56b2d57a4b3b91d5dd5e6abc4e2be25a8d640086ee332d23d205aecc8484068c6702fadc485e418be3fd56da5497487f61f133f6370638e3e5a0fa9a1c968f03480498a63f9c62667c6061072293c180472709581113dbf1cdf6e89d5359fc18832be7a2f63492d8932bc9cd4393c8935d2c72be84a8c778e74395b2dfc4b0ff590437b73e218da9a2523f91215be719d1eec53bfc8d9875ac239f67fd55f5821a7c9a2859a8cc4b059bc485e1c564061553d727e41eff3d783f59dd42157e6f39d233f45a402c75298fec329b4a11653139a6e2182182f72a221d43670063d2d1fdf0f318c8be1282dfca186d3e42aa3d0599c6404f1bac27d8adab118b5e1744c0bb056dae6a5aa3b4f6f2009aeb382c9b3f1755ecf2ce9fbe40a62b662077f7ae2aaa298e1e5ef639a9fa19e0af5c1dbf455fb374f569be139076e9d047a914016c7cf643a5e0f13fc2db10a515d0cbcb9ac4f91802f9541a52e1d37be0339748745a4de2284778e4bafce57b85c57c0fa8e6c02532aead05a655c32ba7d98fb9c2e649a82a1924ba9718993b1fc8d196e0337a29419ad8c7284d434d8b8f1bcd2c2bf98b54c183a7b4571cdcf53cd5da10be812fd88a8fb905e0b8aeec8dbad2261a93b0a0c05e4ac5fdf62915ba6c0efa84334f9ca0a263b77e9fdc9b75066082e62d6138a716460b001316345fc4fbe37cd74aca309a104cfb76a82bd68c12c6c2717bbcebb7c4a66b3183478c9094b5b8e5836168d1de982951899dc3b994b56ebfc1f5f94e25518f24c668eea41c9535d3b9d2606519bf501d744874a034387fad34f830c6ee42eae2d8db5ae510dcb9a95128cb410a64c685a1d90bfce191bcca4b9b11a35559b0d87959e2a6bbb0297af91ef1e7817d813f266894dcfb7268dbd603c2e630848485e2c01eb2140214adb0d757c5001aca1
  | 1=>0x3650b58505d488f64ebad4e39a634181b6dcf6ecf21b8bcfb13efae5efa12a012a9a01344dc53f8bd35a98dc6dfe6dbb13b3915013f97892db5488d0d887360fac6bac4cfa6f042f6b56faceb864d356d4131386b08179e13995ce74eb64670f5cf1565f537ff201f6869036850f70468d816164d404860de47e3446a2e84728f67ae053cb9db90a37ec724e011320adb929fd9ca756cf9ff4fbe6a6261a0adf0c1351e4b37843299947c8900c05f40e9d2d28ed30e1574bfd1bd7fe5fb0e9b9c558e7f5392963bc389d2c375c822bbc09c197bddb8d1a062c4075dcc2ee34f62b952a0cb491c2d4da9e5c291840521c2e9d837238d0aa2ff501315e47060baf5ecb48f0d915db99c5a0cc8507d77f165771123e3d2b836e77f7fa1809bed2d5d6bd6d9c8f0795b9910eee0327c78ffe999385c148270c0432ee9b7b4dae585df904d523bff5662cd229f697ac9da3fea0ac02ba6e1d12ce3350131897e094d392160e7e66a02da439f83f969540f45813406af190d8f3c00fbe75750a6e949770ef143cb3ae5b927b5c0e6ae7e60e5deb171ac105af61b8bbd42222724491fc66b43b7211c070286aade2007dcfb95a8f917ef3f087c31b83916844e2868630316fc9589e6d21ebb4403f19d0092919742d641018104c68eafb4032d5627285cb08fa3d24e5c8249a45ab55d7962f6f775648bcd7e0a6c9dbef024cce975a0b2993edb9132225fdfc51c30383bc45883e53291070d8eaf6217343fbadaa600c0fbd700c6357898416ab757900fe3a56c52f88651d945b279da2f9caeb7687719ada63a11425b427225e3d72926063e2630cf7a8ca0a5620a28cc6286a752059542d16774075d83974cf65d5b41d9942d6389d3fd2340fa748e30f77608fb543b2060b23c63274b0501dc7947f747fcc50743ac3d8d56458216a335e3077a49d18f333c235988a0629eaf7edb3fa0d79b8f841e43fc47a2828cf55d0298b58a7d8ec1b64a28999ab4684f4ca1c0e940a02577795d271930d17f998677d4f2f392cfd6a8b868a133b83995c007770c5eb6569c678166638f01580ff36912bbae6ebbcd1bea7e177f6b1d4f53facd1de4a8e90cce24db12c62f87b86ec7b44a1bd687f5dc19efc9d65c5541a0d1b9d8c7e858b9c9dad2f169b06ed2acb2d4db071af413980567e9713390c18462e20b33a9d54df1cf0621c42a7c5a80addb6e88200eef31247bfc89cd0b5fad946c9df4f2d7441c7228888dc1b626e784ab2681d04ecb8f51d26dab674f361f2ae0aad8054d5c16772844f2d61f161a5c6449af0f18341ff7d991da07ecb1f048dc06925bd6468b710b2abbf9095f04287c29ccf0bbc89ed548205deeee31de945ff8fc19477650582bbbfb4298dd21d999f60c7cc085d8021539efbd485c288645bc1163634396525e41466a772160d72c36fcb
  | 2=>0x4c4f99beed22fd56c5a8fc9c9405008f2ab017437e668c2f7310ca1738c829c139a14a9b032a526b54fbfb24f91a276c0dd7ef9e0373ff6bb85f8c698769c00879f270983d900df2119536e99b5b9ea0ca1936e8f8b87970bf290d2492c01704800645cdbc4a4d4c1da4904f93498ab528b33d03bfc5bd105379327a926df22e68a8a67f2b49236ef389b93e38ae7240a75fbb60153700d489046086114c5d69db21ecf91c99fc86146fd31df452f64d12b39a02d916e47f4fe9c747cb7eed78158189894449b98fc1730804a25f43a693b320c0774aec3bc36570550e11251c1b32f3a282400577a6595bc687ec52391867696a2477771eb159e8cdcd8920f23a9c678e02738a0371f9726272727d41c1900fc4caf05643d3e7557c3598b49c929c225c57f7d50ce619a99919727a42513990591ad61d501cace3d163b698039732622629a65fdc3ca42b8aa0bc44f2b342b606d2f72e259897464eae448a8ab6e6f863ae0cf9348765b6d0f23f99a7342662baa0115e60b3a4601840b30754d072bf7e5781b6ce8f54aa0e72467f44f1ddc3534b66c063bc44f6c1e3d0987cd90105161fe0c1b69966dcd5515e44acef1849add6734c62ae60b3dc15880c1af1d8d5e1c18e9f73a02a935c64261d337addea632ecc32bb4b419a8c8a079262e776c148c88d260841a9b90f2e3213c422d941edce54a1fd344a6f8883e84a09b7501aa0471bddc9497392c8a34af7801b3f54b483be015476d777fab790655239fae38f144787429266bc5ada02a4ac3f1812864ab601600dc3a2b96ea8880372243e892f0b2a298a72053859deef4fa9f53c714ea9270913a52e436c4879f7148b05fbf9915ed9ee508d01fade728d49a872bbb37443692194eb20cebc2dae3b5350b3669ebaeb41e5a6541a476d4c50c8484fac624362a4b9c1aecd341740c4c1fd34d5ca83f3573fe1450cac218415d4c751a2edc881720c2e86a54f24e25e556f0dfedf0fe97277282d7cff75be95379c0c060fbd910bcb28233301bd548c0ed0b522ce006d80459fa427448fdb56ff5787870425e2a8e37247bb8d77d0de6c61d69c113dc95988c7f070e629f826bbefeffe632a56bbd4638b33523488cc85398f7d6dbffc10702d3fc3fe00e0a7139e1457ca92970c9b419231b7aebf3241ecd6a3b54665e901b3d8c0fcfb33c7f07c276194db78e9d3bac44e17367b1600bc8657bd81afeed11691ea6ba1ad69cc7635f26a90eca0a299709f249e3debb8a2dcfbe8386f691a26d30ea30b5f92d7ed54304862622c5d1d73b86907e3b7be00cb28cf3d618530538abf67cec8a891f8a45a65566449fad9113011df5302b224984b651a0d6f6c15bde008d2cb4ddf5cd5a417a50a7539efbcece329058310d38f866761e80609501c6c08da43715588365830dd8b7dbbfcea970a97df
  | 3=>0x178291fcb3346b77779c32fc5ef57824ea91bb0e38ba9f043390413c7fe2c47f8debb079c5339a49cf99c7288f3152e02c768a277c57ed5c8901bb0e9cc4a2b484228e01cbe7ec710971a892b6859ceefef55fd2d6a10854b61950afce7eb0ec2c617fab0bbfeb023d8fefaebb46e42b70038b5039127d662d2dce216f6e0cbe1c4e1157966b78646d8766fe5438344817325cb612aaf69b287ab998858749f41a45d03005f979677f785779c677140ca896bfa974252d60e11c0c0b2c3a4e7a54b19c27e7349386fcf4918d2bab2d0ab8f26bd80ba06b50fef8be8e3c3d1c4f29d9acf11ec5fa51c58a511755eba282436b9d4e1494b919e34309230e6f6004dd0457ed2684f46ae87284aa2c131dbe3c56b5faa3546f80e9ced2eaf9784bdc5d72134d784e048ac5a3db304c8a119d53d3bd93eb66afb659c216b404b4bbf2c5a6e13e221b682bc49fa5ea6bd7400b68f7704c1040a9ed28d237cf4be8632ff2ed0c0e6cf0ace94d282f11517677667c4698ea45a534176892cc883dc7e401cbe9b9b41c71549d08fefe770f67a75a59691676a25d7944a3fa6c0bc968b2d07fac9e9e0ea9e6a17c45cfdb267270dad0d2ba4e04f75e6d432f6877e3fbbbaeea55817509651d97684d3b353fa81ac19ee9800f25cf2787341dcc4a804ab5fa4c019395401901336bbed06ab4be6a79b773ba89fb78e120b48b9484af2f3f86b635cf1d865ded5514348d1b7dac016ffd83e120ae965602fd69289bb970c22eacfcade2bb1d0a085f99ee94c26aec98d98c925d3d9f83deab056706d750b4ff6d0fc2b3a7648c1d9fd3516f0a579722f08c4e247db5b2001799019c3b4b1f3feab52512ddfa1664fb4ee534d0566ed46eb57e8dcdb8655b83681d807ac6c4716d8b4aecd2f05dee3d2eadaa340d6ed56559a4905a7bb62a5c150b83409e4ca510d79a23442af1b31cdec4676a9d89bab5a60403582f0f2a2e3033803e0025a551311e225226c224037b0ae68995e6226ab9dfeacad13f44eb8568b815f2b74aa98392080b3d52cc8515779318d67ba51488ef2f51d25214331e253380d4f593238446b12791773912f0c2a2b22607e778d3c2399ae4ff1b7ee3dcc74d85ea30e7ee6b93b25ddf1e750163185cabaf8ebaaccff501904f6f9845b00dc2a8ee68ea81d7e9ccf40a6f6af13b2635ec7a5e3b1a3705f81fa77e09420204d1cc4250c30f676c0c4942414d66b93934bc3ecf1486e8c7ab55c3c340b50fdf0eeba6fe0b769a7d6d562cdada465c25e0ee76e34d5ec7aefd9246a39fcf3072ed2b984e26155f3ec64420131133993df73b27bd55e5c241fec11ff6e29a858e2b47cd7e3a08d3dc450d1a93f72ce589a15d47610497f22c56e9c84822f16c8f52721debda1e30920a7fc9264bbb37a7536759154b1b1d76b313dc0bde949c466f17667a
  | 4=>0x833401e7925e90efad65b4deb9a2c0193983d120e3bc0cba080d136debaa18438f5368bf3c7cfd4541a988c18c4617083425b7ca324c05d25e31ff2acad240cfc99562acb0f5350cab694c43a11671fee7c6a09abdedfbb4797243c748de0efcc9531cce9b8cb183403fdb53384c86148ca2c1e5f82b14411cd577c97b5c4720a6226960fa349426bfd3d3987771a74ca896fea21f69f74423727af12a709c11d87b4e772603c50d4f28175d6dfe5e56df77a82165165487505ee11d2606e6f103085b7d7bbde43d1e847fb2e9637480093ba7b929ffde26bde1832929b89963a29d35afb1a133fbb3be68155d4a0746a992677bdaa32e76c26b25aa7fb8bf0064e6abf9fa53c926271f8f298f81339db71bfc01fa2741521ff914a56202e7f7c6d760c1baf83e68669b3a472c6f49302d1d66377f1496dfe87077a8aeab3054fdd2fed005d9de0379514029a1220085a683e81a5780b3d937f33d9a76641c2624ca1c740f52c5bdddf55d3a8ac3079569acd8e58574ff00f4297f9ca7597e2ec82fa149341e9066b39e9ba25af0461a51749491415f086966054af65a26bfaa9fc67ece2b390f5849975e24943703b531b2fc9e432b254281ed3e7c0fbf9f55e191b99529f1d918317cf64dbbee44c4dc6ad6e7aa4f3ef55ace3b1d456e8798172bf0d7e2c0a3055f226bc4207906b252ac9eeb87ab842ccccc629e6f4d71d42accbbeb5cdc3688c48df189e39bf22394e4f5c93fbd17d6d883bc868995313d4fdaf5f02eb19b7fb657478439a1bd8360d724067f164e83281830efa7292c32201977b97e9ece5ef868a96748337e08e3647d0d45ac4fd1568fa33d50278f847b0f421128e05986b23fd32adbb967c0679ca9331c82716ddfcd614b3468a6e6e0d0ac40a339cab9e0f02827ca9eb0d8d405bc1f31b34547f9183f07d9d5fc25570d10ae6ac34c02982e7b2effac8ccc5c7bf3d29a0aed430f72bece1049f13add07f82a5a353fb035395bd44abc7f81bd8d76cbf887a57eac1a86e205cca9cf033df155dbed41ca5d49b54f6635979acc55123f96d124932d294116dff6cb9eb9ce9b83241f90a3efa6038fee1673a4d52bab4aa0347e91013fa8308929f81587173c915dc542baff67c3b7695cd1aadf6cc7a329392d7fbe03b19002b34843e1b681aac8169147827006dcc30971dec0b795faf323c059da1e2804ebb2700ea87becfe6e59a0fe1949a62c0119d21ecc579d04bde854c3dd59926f3de5b3a1e7337f47a16db037c2d102144ba65e2073b6f787d79be1814841bc567618338acabc7131efb8bfc3fc6f22551482a6e2bb125a7ca3e4d8d73368f9d93d620283f1930731bac2f7118c63a2085953cd7b31032fdc6b7b8403845e67f9b9b103a33e6e7ad2954468e3f14232d74f8ad5505af7369ec72593e15f0f8f990f2278b0
  | 5=>0x6bc153a3d112418097bf6278b11cbc8eb0b047fa1d12a2e19c1816aa06d8de6669a864fbf5755580ec58a4ec5e906c2ef48318fc8460cec6e166bd64de878194840b37efcb7f1c83839b803355788b16d6fd818012bd6479c4da4655b42affe8f11da4670dda789a0205505cc8dd6d69c1e7b994c4c95e8bc94602e51eb8534c2ee06d852d7b2ed555f5373a0435248576534d983f297b1bac9d392a16be543370ee0222dfc3c2881333e3c1271e1756ee10e12be67e7d289842802a5d9da5ec65290eb89d89980c2e014780f78c30bfb65458eac911ea7436184cff9cfbf772966b30a7d95042e783a56136c2b49a29bb80aae9a27163ee66f978db0c4fd5c4fd2b79cce8c58579599f958c6ee352a732e6c6a43ec22eeb8ca559772e1b859a23db4324f37265b6f696811b178837581186db279363782e0ad5e7253a0ce619063f3a334d3bb7201e4c81e0858a35d0d4fd6d0fa50a42a2a63d9ecb62ad62d734468619c8fde7de59e66e5ffd6a8297f4cd1103c7957fc5dcef1e195e04062dd7ab64e0c946b6b7f6a97ec61b032d10f3caa4c487c2dc8169eaf7837d2f11f3a920fcc8f533125cf69bb2f29a26e14ce29b62c8ca0473935e33635ffa0d2c971ef0aecb97968c6f13fa0378fe8ffaa70ceca7ee742a9f4be07de30b0da405405728c76c7147f093857d6effad0d373ea6e1a8e9f753ee1864229a0fa4a2efa96b98621f9eb432222c9842e3f9802ae280d082a8eda32f2b3bffda26285e0e3ea59ca04f90e64fd994c3789156422d895e2198ab199c84ef9dd4494d6f3989420534692f9803cf050bb1beac362b3cc60bbe152cde0530e525f0b746e3f18d5e0b66062c06f49edc2e4d0e4878b076a8e1036e556489b7b2f9653edd775e20b01ceb3392399d89fb4f1c6f1ed74a07f8df16d6a9eb50c7cb320329bce4b2764c6c7c3ff8eb9cc623538e8e2a7aeedecf00ed80a641a47c332ff2776f227e4627dca5022902ac36722fef3a9ca29a5993691338722f58ef4a5180634ad625e1091c2be41589905c521f305f523cc9846512236a2ba6cd1a82b74d585f2e6e70756255ec4f6f2ca178fffa5528cf205ddf1a8defd636de44a13b7068e29905c366e2512d50a85028eb1fb2937d182a764e7b2d71ecb2b335f75cdf2d8ad611606bea5f20ea7e806a5709e70142188aa065d96f666d4c4a3d8073dd9480ca454abf15c132209d5b3318488721771f7aef0deac41ff61801a09a806f2a078a7a3347dad4de685a9c572cc20f099c305cbd80396ace6649da53fabbdb1e42381ca7c568b58efd304106ca7b0438dcf70319563854bebf2cac372aafba054e3fd6b512c0ef67a27f0322b3e4a716a386291abe6d8d3ffcd2ab8f44ca7a3e65522626a0054ff54fe9d50f1b7fc22d71b541b49d01e7c09f9a01b250cb9e62a859665c01
  | 6=>0xb0b59166f5936de94def61c3826cbfb67a44f43cb73b2086ebbba138eb7cc047a1aec873f35ef5dcb87760b5d3ceeaa4a4e73d8b512c03179d7ff2be4e8d4e94293b0bf1f00749d0e22765c2bd81cc77ce01b1309bd32b451537b1109d91020120e649048fa2001030c902b84487c325a6cf4cb2c325a66bb5410e389d2daaad99000e1d5891d695c2f5a157e63421229d2cbd32959970c77efa6080d7fe224dddce899f2afdb0495d7a72d137c4faa24b79cc165d2139be0a4308bfb2ba8fec7794f554a96c6a54b57c1ff27fb2f006fa0408402101d72ee90dc9a85747845bc18e68583fd7890566009351650926270939a48612913354aadc60c5dc06317b009fd1103b90982c294e1cd1c1b258c1d7e6b05a241be9a83bd19acaf8bd6432aa5b5d0598e09fed8490ff001e7c8ec48764255d62ae6b6a166e43b8a510abed27690ff9c2d42ec71a94f77cf490771af688d7f4cce956ec4810739346d5a83a3493d7a7f9595365d07179ad68b61742280da00cc085ede05b89995748dbb98d44342a3befbf53bbd8938406a4676e7081318e1b109df9f23259de1010cceb03501ebbfaea66281c21fd1a8f3c49521e49adc94b51e8451a6c5210ae3b5326b67fc65e32cdd924f65afec9a6d7fa68119cbad6459a35bff0e4bd71f32329063ba2639d597f8122e48c9a5c6398cf222ce3a6c7202f1658c3bcc45bc0a581a5e290ec453a10d56ab7cb6bde11065b5b52df71d08529816e16709cebd54151c9c5c68162aad776408cc8c4d86e355fb79bd2ad371ef233b08a070c2e91e37416b1cda60dc2f4e4b3f572b4e27a377a981c58346d8e91750e2a9168522bba5d0386c829d3c4c4575882a42785fc9e7f1501c52021fa683e8a0bbc473e1a96414aaae23614d6d724a6da5e74d2ad95755b380da88a8f42ff3e94706e628ee6ada7d77c82d1259e8b727101f5ee1d446b7cca9186e7b74d2e31e36e67ccee0fd398606e3510ff2c4a704a5adab7e855369215b0094638cdfc598e3a157ddb1600341d2794042d90e564438624ae9784819de1393d0730fd192299e312d57c64ee9256904507375a6aae6aab89dd2d8b86b93083a7deb1eb6ba1f9ea4894cbfdb3e5bdf4e3208343df7e92155be218121439c6982518cfd7430af2ef394cb88d8e488dbfe29d3608f92e86bfbc5b42c2c2c4f171cc83b1aef6be595b08cdc0dec66e14f18a3ae5329057d75edbec45dcbc9e807bab8648e0eb432c86e2d4245c58d19fac863faec6ec47774eba342cb89aab1fa5b26b32804da79848d0a21eaeb2d0876ca54cc023b85920b800229de8ff39abcd36404e9fec480bebd610ea3d31bb15c732e140240ed563e81ea0427b7056ea622d17ab62cadfd8be9293a4dd90b17ae02bdb3a2da51a6e37f4730f8ca4849a68499647d2a1d38ccc69e45ad520fbf
  | 7=>0xb76cd0630a34a53399f73f66120ba526665923d05a37cf7a1e53e281d174c502da13b8777716c0c6331a04ae152d146e6d9b7de6aabb648e5eac0af72777d7c96ffd1e665ed1048b2c2f021702160c616157253fb781047fb62d22a1249503ff4615b55aef96694deebaad5a127c2d9c95c29764a24f93a79bd97044800dd33fe86b8e4cf95a6d82961dedc26bbf7b50ec1f730b06554c2c6ccfff7ce9921a11e06f1914f7bf3ec13806b1c196e5424aa93699be18e92a02259e63c650a27bd2425e7ca1fc4e47a62189f248f71628ee5ae038f93510073eb133605845585128e857559fe23d32d3c294d8cb794a3b7027d5c85723010c13160530eefd619e8c895dcfb51f280cf2c56e3d6bf9dc106d89b5661139bdab29e75a29bd01dfb9021762857c5a170bde19a5baf6768b6b5a079bbdfafef58c9c87e7668a17355c3fc4334f7a56d290b04a4b1219e0c0216e79746dac55b671882eb15128aba2b923e13c2fb8deb3393394eac5c1d7e1c096a172cf65d23466cacbcba2271895ae07f13e59e7832e385d6c0bddcb375691092ddfb0e4c73cc3dbb6ed02ec0fb0bbaada3da9e0eb28cfc98c02760f6c7f14c9445a4c0c356d6f09f1bf1d25c43cf78850696b44dbec46c8139f018b928c373af9f2c4006e1a9e95729697e940e0210929059c7c85f7b6f88b4ab9aaa3523788374b5100ffd40e28c8133fe58be596252ba8e4c9db10196316b298d77aa10ea5a5ed890343b724e962b806f81e4f2945b0ea0b6f1cd81f32658efd0cf0f87613fa7ae4d5ca2ebd8d04802c3faa8dad916d8dfc6999ea040e35855fd00bff7b42808762fe53c9439df3d303c74e57b4bb652f033243dceae053066e2a044b6c8a444a4477aa40ba5830da9073a7c7a8d20eed7e68f4f0db2c0131f16f5f03a736ac557fe718ba23d96351ecc8451a74b8e9956765750c8d11536ddda51107ae425a65ee72db803dab3da67be37be5d1f7a0bbc6ffe3102ce467f210c02f581b0154e38a07d2b05dd94881fe0b6f614ce7ddaeda9bb6ea2d1f601ee927b746b1bb960c077bdf880b70c2f9bc4516187857770e6009b435bc5339fb3ce15aadd1d909305777911763c8850f0ec69c2e53ee42000872ef58af8e019f8d887a97b2807e8f8304a5aafa925f4f595fc5f4713af9243e77fbcb7b956c3792c9bd3e85ef8ec55bb4f32624f457a17ce92f7d3657a9abcef9162c7787d947c6a40aefd8bea1e90ef0f59e15b45916f4595aadc4aa92b43ee6e774ecb75211a21ff2df9eebd6b64f56d8281dfb573dd76247fbcfbdb59d5185ca8bddf3dd4d8a0f4ad9ba4a73ce0552c9cd1425a923df8b3a39ef837aa6e54d6d81744f9b3c408da963bf8c8b4bd9f9f73662459951d0019901561790f623a9741d434c9aa9d1cf6fe029a63a63f6a002709221bb5ee61d43169f36
  | 8=>0x5de666a498c72f8129a7b021af37b31457001bcb08577d92e8f6043d5a5790a2bc0ca20d8c1d34ac98bdf297e91c1f56c6356292eedf6a0f29d08a68a1697589ac46a887a1700755125aec3aac0b2e20bee99d9c89765ea7f223fbfcb91184833d38e316b2e95b5c62e3bd9f4b41e6b12501726a695ddf3e4aa4ce5287270420916b50d7bbb128616338c8b8a8edf474af49ac985849db0d5fd58c3801d19b03fb59404a411d307cb83e868460ef5415d05f8859f02776386b0d844e728f1143769a0280c298205f679165a7b3ad43cd6048e5632b29aa5fb846fa636e830b4fbfce98b767b1ddcb2997e3ea90a8065983727a2953cf40075debf99b762495c8fb4ec59d6be77c2b8ba042d2f151addee0a0ca31238f0c8cc4a005f952c37e13919d94c1a120a7554675f506017b7d50d4f3bed3b1a2e9e78958333a2258fff3eb5d129434d9447176a626f95091d3d495d808d41b2d00a256870ffb5af6f525c86558b3d02260efc0017636accf381a12cb9a7d033dfa522f8c836f09734cd5be715d8af3ac94f45b8396efec423544cd5146ca6bcac0bdcbc6ac8d53c53c8a9d9a01c50598a63c7bd468547c54405c654648db34fdf573e5e0353fef89a727ea2e70e9505143d319d40730b7c62709b7e2565b174e58719330f6dada01591d7444f1b48c1bd43dc70da32cdeba56e1694cd076ed27e998dd304d1df2695c6d16c497b58e71b0d701b9e2f35117cbeb55bb312a8a3510b299fd4987126ed9e5cdbd54400965a76470815b8afab187d593a5df418421b1fa6d068043541c79cbd30275caf1c919ef8c19db07ee291144f66119c02d1542d77a00371dd80e22a0016c56a252402c00075ca9b491a65992436d2314f93cdf85cfe5198e31b91f29a2417ef0dfe84afb4101e17b6df45ee4df9b695633c16198921b46167c9b2407593190001bdc60ddaaf6c1849096c045c6eafce5158436ea91b9a1d583e267fff5b41c56d14fd7ae5d117cc1e24b8c59bc112f14a9dd004ac8adb80595975db5d05b75bbdcc7e8c9f3a3631a2711e67bf1bb4371be54ed9b0bf60d23f97024898459e39ebe73f3b5a102a396424e728234b89a31a37ea9ebc12d72e5477a4d3ab4e1c7d7bd5bcf7e3737058b6a4009db4798667643e95b2d0405e139c3e638c90b4d940212aa9ed52b1bb81d37ed7ca44554d94d85a1ced9478070ac9b02d0f243fdd0401f1beef2136c86742a97649df7840815d80320cbfa4c8478ddad081e4cf02f4f3db8102003f83a3a23d95dc7b5da125fb1b2fef7d648f5bd286795cef95c41920d6cf5730f9577734b79aa3feae0cd3b26723bb89996165aefe3a58b83593208b45af1dc7b14234cd8845ae7055e18f091ae7d6103880e230b6746c6c0f9d85ac9559c67010d40c2081f82aaf85674fb06dfc8ba199abd6fcd86f3dd
  | 9=>0x30f2dbc847f3573f97c781fd831e2562a9610a042b3377c103e2f0ac858ca4a1226103b01417875616158957c3e40b3fdec35601ab1b17e66289de711c4203796049cae3bb7fec4192df60b8e6a1d3e482f0b58bb5513c6be1b5b6b3442e3a0f645337f5861ac11c681204d35bfd2b555d61e0e7dd0641fa98c3eaa961a8c3878da1f3fd5bf1bd9bdd13b6dc7221caf6f6c20139218b0de95f3ed6794579c2bcd3574231e3b1beb34f4774c36d5405d4d4a29ddf3b490847596c932b8f37351aa4e4af1388c4942cc15b2294e6204238f85f0973bb705165e51a617c558605dec102728b42dc3d024e34fd7fccb3b370f93d74e91eb1935e7735b44e7290cba30fe87094a79a77f919c65041fdd28e3eb0856967274f55adcd7d4a59c1faf4ac70d497a0dab9c7b21dd977b2b40cfdd162505b0502428042cf458ce07e6cddba547e2bce3709fccf4c4f9de295420b9a51296c8cc0082e5b8055b37258662f8307d03df74b54099b72d8333c900df05a9bfedb6741924e292fd96a8fd7286dc391680625aa22afd5ae159ea162e3a5a941465aa494beaf29ef1a2cee4076232ee02f4fb80dca3b1092b566040e2cce8f632f6d8f46b066150a34e52951e449151701852f4fa3d058117d6ab09ddd1bc96d918350e8292283d27ef7d9f37279b9817b3e227ef0f584716005128b4d1ef6e4cc41232f22dbf6887f8654cfca29ef1384f2729af8a6b89491aaf9c14642619babdb59bcd0768c84029533ef398245e6259bdc0f405e62757d387e7128f473f4d4ec2eb891f69dcd66f28563fd3912c34feecc25ab256f8eda65d25ff33889ff8c42e7e62e8e967ddc9265080b8c3b84bc99c3bb90f885e006739448a7742355812d681c74817401e744669fb26d8f1290d9bb81dd6b3fe2a939e9dc070fe0f4c486ed53c96efc4e8a2fa897660fd70f034c5d471cd42175579ac01c8f16bdcb7605622e26df2bbdd9889d2b7b2293c904da158f1cdd06d66f99925b792352b04744695c0b97c23313ddf76ae2c3ae6b0dac40f9ce7400afe7f35c8a04d14fe468586394bee5798d8f2e795e662f1d6c415145a09dad9db1d5825fd78ec9d730d86715175365c5bdb254044e4947741c3801864c57d12c45f858533cb8fa03d33d66673368d78b5c3554eb03e91057b5116273e2ab5b980e81cb1e7d295fec14150d2076b42e50acce8c8d290dad9641dfaf0366dafd7be209d3a0b6e53181215ddd0e1df3e61a01be08e7944ed2c1602769a10f7e10af1938a0d33c5a730b0f11a6062123eef7ce4aaf598aa530c882dcad5ab043103cee6f35ba877ff37d4b0cb327f67ea1724510c8f0c30a13c66fa533ef0a18dc972c6b0d483b391fcb18e20a69ee3991ee7184dff93bd37d9cc4f18b758bb4b29518c4e4ad16fbe24bec40cda4cde0a7a0fbf768af998cac16
  | 10=>0xbaacc4b03adab2e05d5bd4e0ef1da459b0b523c6bf65a82a3a31ac4fe8777319274138200ce920fcbbd7031ff4b2079c246e3aadb46b12c94cff28fcdd399c4b2f5c01aa9abd05e15f5b6a3b3d9ef583b2ad5870bca03d3213b5b7e057ca916662447a89f4c7340e748c0fb87dbc85424cc88784e35e02aa3aad44eade42d904acc3c51f195cd16e4a36d72168577a0df765e42bdb2d1b1e7c2398c4cabf68e545756927bb45048c76bdd967863cf366c27820465e82b7fe541a820429dbcf6703640ad4e5c4cb7f7b6a5f024f696412348b982b52ec07f9829e91e96eb10105b741de594675670c799252c414f311e706318d37d49309384c548d0ad25a5080d99fe88fd43a1c3d421d735237e0455a0949713621af261224fbbd40deeb9ea29454e631a4926f4baba97d4aafcc349f33c96424aed81a12cf2a0a98cd3c0d5f442b1c9fc3ba41e5ac75eba35e2668bd59647b21de08790c4844c9bad060f43fbd788c5f86950996b6a924f39f82389deb7db43b5dbdb384becadceee9341eebe85c644717197e89a5379feae1ea84df17c6cb1fbc7ae9fc6dc0479dcfe2b59316b730bb704fc5c8e09d27614915ea29456c493a2da6441319659bfc15eaaf6bd924362d41c8467c3e44777969533f9172151ed7ddb6e6d5aaf0defc5729d959ac19ee294e2f8865063ef3d3bd369003cc131e7101365522eb272519e71507d6a67ef39110bbbbceeab9ab3f0e8c2fa83929a42a57e2f690071e4f1f41f76fbdbf28f258bcd1bad7907a814b124d43c88f9f2f86cdedaa8d547758100404c4edc55d95156c01b722d0a5a3ce70ce86d88ed8dcb0784907d3ad31e23559ca3f7f0c10549a938da6856df266965c5d105c0f7007f6c225ea7e3e2ec38fd6ce7d9f96e4702a2dd6379a7905668ccf1a39b1d5cb002b7500f0a109802575fd3de71ca0504eb1a815410187de18bd8399dac7b3ef1374169c72e1255e2183e1c873828985c8aa4f03bb27e49887a344ce90f59f71c85a70f176e59c976c41317b3f3daba57db5a52ceca5a9b0bd67152d08a60401e6ca72abd1b80bb31a6cbc114bd766eaae9a9c9e831a1575379b9f5361f736b0ba9098497ebdfaacd799442fb7cd03bad921fd9f0d6901c6c6b8d3b895df99471a805c74c965a4b06a2b055656b61bec6c56bcc028ee614d4a6c09437d48da36670408e6c7ab7085b80c006b983c9663400e1424ca6d563f0d0f0b636abaad30e8384b03cb65303f9cbc2ff061cb7f6cd83a6e75dc1131c35207c4a9f23465eb22b8c823dc35fdc2af684f6cf0667525c70f2d54c1654e41b78ae8be0b5d9f54703142234e29d9932561cf0b24ebd2ee6498013ca019a44928a65f97a5d40d10b7df4048b7ce0c95a7e3c335114bac87c74691df3227a9e9385054d9590312fd42f9643e345d1d7ec5760f025379
  | 11=>0xa31b508ad02d116f0fe2e3689c61ade210dd43c161331c5ce43b33ec2894bd9f40020c9a89869e0a936cae1119a105fff4ee1dd3cc1c692741b0bd61c275a42362f77a628fe4393aa69757ab43e15f92fdf528489ccf161994614e9d247d1a690a69ef1fdd430f1d6458a9ff2e6e0eeeb9018c8e2e0601d5d34894ad6363bbd5101082f3e50566346ca124e31ad7d7630e7a656cf3f85ecb06369521bddb22729ef3f4ae9747ee3adfe569838da412fd4377d438e243f9cb468ed2ce8fbcbcda26df120234dd2ecbe1993717b725528e2ce78fa2370e2a97976c7e52a963ec7ed8afe38889f239bd9e1001e24395cadc177ca7afd8773dc40f9be26d6af61d9bf9f64e83afc65089d8590d82308b1f5e3f62b528703e01a72f11876da6a8f5ec6089192f45078196e7e6bbb3752a0408f6c05a43ec2f9d176f1bb86200a07d79c2f0bd1d099104700e3c6275175907470919b9d74effa3e9f224954e06afea487706d23cedb6433ca9278e94018a2d0dfb1ee609c6d3d75d2ac394378e2c6d3d10ac1e2ac8d5657198edc6b0208702b81343f147e73f0e2bca66923d03f58ea20aedc6174908776413b91d9ec360724621276a331b0a1dabbe1f824b13ec841dd6aad84d08e7d322059f5ec244da44593beefe23df9da9079c2249a4180f38c609a0962b2970ea325f70841cac4ecf3b2663cd06c1130bcaa06ea75eb3fde50cfbd75acff18e848d5d76aa8965bddf098b6e4e34d2ae5e6a91a24fa46095c207c62e51dd41f3cd40de486c426b5b66b78bf02c041a696cb4ccc67fe22bc35dcaede4c506103abd163b44e35205adee72e47ff1ef6f7aebcac638dffefecfdab94f2011bec53f8b06e96a9e0da3a10b03c41cbb10263b922d8ab31ba62edf241001ba5b8d8d0ae3d56287b8d8a1c16b680bc773f41b570f0535b0f12b2c35f7d00d6bbdadb16d27dd25ae6c59bb46485056440ef2090f54a5a0b94c0b28ec751044a9daa48af0af9166ad8c76c074ece202c28d8e925f39e9c751064d4c08af6f9f1037b048b3094d490c2fa00732cc0a583877ab298d135474679cd9c6610733f42add821b83deab5150576952c2ba2ca68e386c27c17c3186f94b9f7f42583a2d5cc11b7a6e2ae632c9f44b781a46f9b42c355927067edfa4397fcd746d111089430d02f2b304e19acc7ef0198ff6961b7fbe5c9069661d59e3605af4372b06ce28f30e13dfbb4b9d0456995d0b9a5967b0dbcd675a6e4fe02266f3a59e167b2bafd6479c760ba240d3cd4c3a779326eab8834ae30770ac58184c5cd7d6d26892ba1581955ae2d9215784a41c5df71b92d79bac6acb368417201de12ba9ab50203aa139e501077f298d6f8326fd426e7a019cd983b676e56372b569ba4acd8be569713a128248ae73d986890904fa0f09ce284501d606a2ee122b6b0c4d4ca6
  | 12=>0x57e2f674c8feffb9e6cccdeb20d5548433a1ff2664e83bcb73fb700d8f33a06eb3e3c543278b97ed0efec4ab40eda0cc65f8814ae375afb3f58ac565c41113bfcdf48a46c3ba271ef0facd2d1619bc28175215b363e348930d70cb1965992789050c5026d7fb4f95b2707e05e0a334b34d4b0739e46e9e437c0a7a75ec8c3e495ecaa0731f6c7b3ddcbbe98d2839378c0b6de43fb593d6f224e9a97b482b9eb37c9f850f9b06d6a892647db5aa858a8ba0c4ee400dc986574c18d37c1dca3fd59c40828d4965c47fb135e2c425e961ce20f7b10383340195a8bc0d47024dd2a37325162eb3a738d10de2b8b750a36a9dd4f46dd496a9b92a1ee551f6e68c876eaf98f689b62ac2da5311d7140e53e046f9b47c0c83588cd38897f835686ad085f81a27084b1e21b7f601b68b76d5a3effc0e4a154f765d0b99ea77dc24d1e38f1329fa21f303f2daddaa270b34235d927b56543aaf0a883d6f9819ef100f25d96ca4b5d22b6b1267ec998dab791613e7528fdc404dc449632ada73d3bb04fa7b7f3f78ca22ef2ef902dc6c3f1d6ee848f7677c72ba3a555acf98e799154547ac6c61f3b4e5eff2b4aae158560973a15e7c154b836eee41ce06dbfa17648201755c35e4994b89eb3fc68584710a850f194f4a7907145a5851338ea8bcad051d0664971766f61327171fba85a6007815c81d542b96c42645d2c012027eae6ab1cced52332ec093bde2cada9cc7fc22fe7cbef302e81b3c70525102efebd5246aae7ba3eee69b46090fef684b9d76bdb24ef226d5d1334bf52ffa160e5388a9f723d3c99eb78adf4b939f11cea5f87db3e7eec8e0b4a93d98772ba4b62602b590c0572fd757256de222b71bc73d270f721371854c6628bd05c7bb4e2471446e088ae29f379087238966269539ab20a8fd4a6d59da1f3230b841b31866dd027d74fd803816d56ca0c26683b651f1c786c68ad0eb3f3439604ddb1bd380bfeab2889b1213929a9b8dd8118b90543b50b4dec20183c93d6f38545e8125758c4f5dd5726d38a7142af1eb083c8ca8ecb8c30597c9f92a7f29a1bdb78f0c52b981a1551c60ad12836db608035fb3832f330430019bc3ff00fa3d4dfdc591625a4c481e247b46eac8b484af1917b6d75db9571f00a4c17469f6754dac3900577eee76541ec7b0faeea8a65817b712d505b496a944e25c8222839fbd8628685261e4c08087a78e64f33287876275a022583d2adff8e7e98c7f66149f7be565fb016dca79a40709ac9fa704ac8cac83a223591e105c47a91eecba440c052aa61c7f3469699c910450aa92a0ab7cfd0710ca8dbde852f690ca2ab2508a43b61bb9357252517601c95c2280ee4b4d400d960529ce9b8934df5d5b5d2821b779f2d34f2ca060b23ca6e5db541848e9079df587aaf29b9faef2cdf7c65937040fb22d76dff20be6
  | 13=>0xf078d51317d54149026d5db85131156ad5513db0e732e6673bd4fc21fa15a839c35a004b7c3a0f22b0658f545508ef7163832689c3505f727ebbfe10a894db09e523f5c0ada5ecbaa52bece3fc8594604c311917ab006528c397cb683b46a19dc933c0f3a57e92fef83d0f34c7412bb937039b765d00249427e638188dc3eb6357ae6e0f0ae64222ee1adeed30f08a5e248b7408f1f8457d8915ea593631915d3c8b3414150258d61784755c190146b7b01dc183d2d5f292fbc7ceeb8d06db6cc24d2f316e52c25f616bda6fcbb62bdd3ef01b6a6ff78d339787bd365f6ddf8adac8834632c76699f69956682378c35eb431e38432862e1222341ecd59bc48d68d60b3cd43311d07c0d03e3c5e4a6b3ce39b434c85fda928d6c82f176e4fbdb924aab81db2dc3a67ea20709b91de7d513ca0029241ad8d320cafd28aa178828184e89f508dabfc98522965e1d038e11a1f324ab195b24eb506be1c1a52ed43da53277318429b5f9d05558d9f1b153cf954086fe39ea458398b9e5184acd9bcf928d4077177602f0c12ebf93030fd5150792b72acf5f787eb8c3c1629ea43b8ba331cd5b3b2f881dd67e28d60cc71e34fe9da7ea40e31c9d0289c932256cdf0bb3aa7fb7c50a5285749d91f238cc965b63bdea267e179d900b0d4cab9e5563d1c1e3b7fabd4b7534ace61c066c5c56963234fd5a8e0cac4e0de3d5e8d57b57dc074d9ad1fbbd45968511640574eb299a9fc31c83e39d30fda468afb959debced5b3214b232a5f51dfda7e2fffc2f2f9b980ffe49c91c703fdd4d5559bd65b4107d6ed217b5975dea2e1c4c4a7e5b3a8edf0293d3b3248fb59502621eff72c512aee344283e500334016a6316d158e4ed56f72e5a5b626049b6777f4f7a42bda3723c9ed2885c43162de54781761fce629236f3b6b415e5200997f6b9fdb3b3c04d9372e5e609dea67c0af0389ba3c602dd1589351e16a0900399530a842e89141d39e6b14c27a5ed73b4748c3bd2c82e51ffb87248e6b08b10d99a1aca67c49387022519959d759e57ab5ffcd8600e8dfafcc2efcb2789e1cf7bc2899977b611847c2761f755f2ed5c3be1ff41125f38232f06830301baef8b601af57a0e4a7d96af3d3485c37397a83022394a39de8c9fb8f9372b88fd0fe88e16eb597f39e8c9609c1c4e1013b62d4e17c8a6ca240faadfee5fdae9c29fd1c7bd8c45562a45f3cc397bd42d5932d1e96102e062c41004b0c26d8181a2bed0f533be346f6d8c080f77de2901807881ab3bf078b3a123bc76648bdf003370661498d030488d028a8ad49dbdfb57e2e3a43be3dd25016eab489bf7848668bbe8187046c5e9b447316e28b21c36a6499027c7111fdd291648ea5576e41ee6f73616d31044a844f35680af60390cf2fc0a8a68b03014d07d2be91de68f51aaa98d3511afca064c4e
  | 14=>0x1edf4c799900e24800f9f8fca3b57698dd5d5d9a3738692bf6712a80775fb7abaf4902b89029d4c9ad50f46c472f6c0a41d73490bec0105583ae7fe31d4172f54864dee8cf38370d5805ab965a93d12c2b515099f603e4d23517f15050944c365946e43777f9318b0235aa566fa93a7fc765b1b43e60c274727535b7682c4d56029e859d80ab607097f1459920198dadede7f9c918d79f2d0da33d079fb019638b8267c3c738be5b7879fba9156c584ad97bd9d9cbed018071e322163171c501179b1f2034396e546082d0284e93031e621f859dc7cda1636a83e5376aa9c52ac58e7e0e71f98f204b0ec04299db8dcd526d0b1a4466e459601ea53a7ef78f0d7b35895d06f6e5b797eb4bbe12e64b5445fceb16c17dabb37ce174e7d3e9bedfdb9a43eafc3d38e376d25d57851cb3a2830a06b8cd403c373e01166e6e6ba9f7c6749fd1c1afaeaa5945f0d14149a8b2f1745c4855ba8f81af30a0b184250cbe01e65a722cc7b0da57cf6e3a119752ca6777a771c53987081ab55d4a53ff82bea9707510936209457605782b77009d7b79eb924bb02bae456bb0500e22795b2ac736476476777f07c5b98496b682d1479ab7070870aae38a535aa888879e729db694536bbf58d39f196f10f68a93b2bee3fcf8e2237e33872f032587761f0b13065db5275b2875849401a45be664cef9e6740c255ee3100f3b481bc51e64e317f2f58006c8300264df1c2f41c0fbf3ed1519e829b4098b0781e1b68a1cfc44c335c787cf90892bfa425a2c7f25e1979bea86017c1e90e30d9a6aae974934a9c08e4cf444119d4b713a26a478a16cb33d60099cb564b8e7fcf0345e54a4b703d922f3524cadbfe9d3fc3253bc02633af7894a9fc33e5d46d2ae2967b680d9a7d192f168c6b9b5021a05e47bdf41ee3ea3e17618799d80bc81472adb334ec213f4c4787678cebc53efa4adaf53625e049c7e91753d419980af373337e4f87b555e22b2f56412c6abb49dea85b2d737eaed54d8cf0d957535ab3c05057b9a775527c486aaef4f7fbf63e7b2a1386873fcb9c4ee9474f0e4e7f35346bc221f063efa51ce53a9508d60332f76bf78b004e6a6ee373ed29c615116c0788453704caaf9755fb664238c0c16860d4d78449e4adbb540dc388d23fc839703c3d35e36e7cabbd40e2bd567ec9ccc2e7a05f9cb51af978c4af6666b39f772e1c0bd17f9ec33335623fbe36edfe7fdabe423b41ca08a5108ce9de8835706bc636da268352409dcd225ffa6e31858960d49d1f171311a77f505eb92e954b6196d38501181d25c93f590dd29100cb2c396846e781a458cbc8fcbd9e9dd0406f04c595aec3dd58b4fe57d902012c31e365eff02789971770a89270d1a1c420fecfe9173a3f32dc032f6956295b22bfd425cffbbf0a15318a4967ffc2099feba380987cc4282efe8
  | 15=>0x5743c1cd320e8c05b62c3d262c1b19a0e2f2cf816602401b854d7d965f4a8a51506a5e056610bc719bb292d0eb06ec46240da8696c9ea498de912975755b48de417f08be447f24b5015050fe6d4367c139efdce5297927579c31c12ba821a3e3393543b5fbce2898a20af45df45737644574f6f963bd2ebbdfe8a7a7c203e9025710d58f59ea39ab608c9d0ac81a32d2465a298d37618c8c18bb04293e4b46b4236bf620ae2757333e5f500afbb10b57a7a7d3bc58fcd07b409cf92bbb118844d856441a4643db71623eb77dfe7175e863b256e5af5fdbe3738f0ff8b795e9fbcd6b716e6c91199c407f205d2cfbdfab49703d15454b10c3235c81b4cb853012b606704c887f838186a13d496de585f27c4aff005657539ad41cc66e80d823205bcc50122bd55a07ed8fb5ca9634dd6d71315849f07daefdb2e27fa074d60a8d7ea17bca21f6397f60305747bbe308f7f43f89c6cc0772fdb1c656209c7a0ae4020b66494d0f4afe380ee77b71d7bedc5d0b951a8c9772ae8ccbd045072f62b124858174e37ef15b1d91ff4f8975b21eed3ce53e459373ea1ff242a1bda21cfc6522ee1dc900e5b6227ccd8a3815c1e63e8a582ea054bbf6a03b3879a8291948827fa4ba2687ec6b9940333f69226bfa82788e630c5153fa5feb127039fe7702c6cdec0e4222397ffa55b9e9d186736f704d3ccbe59812b785492f79c6c4805c64ac57124f589b771c291f03d596278279fff857db6b928d71309b0c93924e580b75451109c895353faa37d2808109f6dd0b2f2c24bbb1e4f3e98d725ef9a7eb53c54cf8ab01d934774922f4baa08848770cb0e327af4fe63874a4b6f6b942b8e3d78d15c3f393a82d01c0147fd62e281911448e266be7cc655f56f52ff0226d6534996811dd255c0a7c0039daeb99c94abd05247776d54b0f1cef62296846349618c7e44937d7f91287db79fe67a0a36e15eb9d41b864bfe189ec1b0fc6ef568ff17c2591b6c511238010b2db11011643777b788366a62f89cd05a8bf424ad04b7baacca05949bf0b5ff4265a6bf0177156f1aed10d163f3460d210105facac972bc94badc57d81c96842c7a6332fdccac07255e58e248fb6e7329afb94602bae2db0dfd209a4d70bad2ed60301204fd0018fc0a161d53e21db090c3033f4434f04b0161a6d6b276cec51fa4f3d016d72a739c781ee69f15af07c472b341d8684b85a35b4a1190946a0feff73af43d56d003dee669d3bb59d5ebb8eb0845ea4a0bf5a68926e72e02aa7d2e2dd0683d1627f4fdf91223c3db9f8ceec5d33cbe0c01ac702a255cd2614b1461a6ec8512a1228c57d579a23a49d5481152ec84e7f5e6c7e5fb08045b7dc0064c432f3331a26f9bdcbaa8fef0135aa93119ed83e46a5f1b6af7946ff4df002ce0b93318cab26c7aaf11be9160789fef4021ed2ac2c
  | 16=>0xb224c2bfa34c51d5f6b198df649f7ffe28dbcab2f1f3885fec54ee46db3f9599991fece17bf5da955828bf205f4cc1ab3f479a89bdc29b0c66499b90bd277d252165e1a410219ee83397b2f4bc3f10bb11d6c07ca6b36748bbeee43a6c1a996fbbff16061b7c7feb30c88390e6565429380162648240008781923a310d04096b28038264bd0d26b00b6d1e8c4df0a448008f8eb38cec9bd4037d5d0bd17aa181e2ab131b475ca11844cc5a9b7088b6f262797f6915aa4f034689e1d10a96e4d7a79001d91c0a025a21ca24b1c17cde5c1527d25f8ac8ad3fc254fe764f2e15d6b0973dc362827c303517540cc71511a5f5f7ef206fe99173cf3010fc0bc397528d8c8f5c7c1edd8308a51513b53415e3b920e2c2554f7dbdbb74d0797e384cc565da46ae41984ffe431a08f0379f44153e81dbab1fc1c3bccd5ffbbb9f75871f369cf91203e768f2b5e2bfb8ba4b1d6b7604f14b0bd740bb2e0b2eca1bd8613d2521b56d8975bc3c3986e48686799b6475073ab72703b9e9389aef3d2c82ad6401522d81d0386c7898d47271b86a17b8c6bf7eaae8f7adc0c8be8a8d63587e4dbefd8b6f7e482a0bd692b6b3d80b801913eb6e312aa1301075632169c22a83415bfc3a3fa9e35912510ea6bf1439a7100731f69f6f67d6d57098ebab6bd7132ed9dfa2a9e5d5112edab86a6ec1d99fcc47efff3d22809fd58500d264fdcef1559296373c7242fb26dc01a22178603549321dd71df36eeb51418923272fc1afb3314681c9b51ec2a3ad796047a15cf45e11332dcb9634967af9164d3e3990a88c0d9db5689bd759d250ed870cb8e557cb3acfac5e0c6a356b5c9cc939d0d6f8d7b1c0600a5e485b76da1bcde209f8aba1ebf59be7daa4f7703f4bf4e98e28ee3fb5c76eff09c219ef2552c09a043f0ad03ccf93ef3ace8dc915080781585412ab6c08755d8453e05fe35349017db93efcccaac12e640824a06da01aa7472adaa1efb3fca63a211932b43d5336108d289f64d3b99bd364c70f2e8666d63cd0b4dda908dbb11c24d974aba8c76da0817d74db24220c301667e669d6f7ef5c4bdd0754c730dc9adad3b164f2d50fa9686404b1492078979ee1c9fbbfc6123b33c525d334bc4f9073959616f046afbdb317980130b3fb15ad24e3e244c206540320df42ebc804776641aa41615fe9507f292d0876256993848e8056ffa9683994a84657f9567fad6f2814af8d72d0dc04c2bdfc33268f791fed90e19960d059dd9b69c5b4293cdf1c2d0c75b0d0115ead5fa7ed87b035fc714eedf4eef85a185295a7b37d072b7e91147dca94c572d20c7f66f0f184c7ecb718a7db8993365c29f32739a5968862192aba840128906be5ecf48fb38f755bd25dc669696a6131ba7812a32382866a40016297f3a8843c84ce29e24cbdd5ba8e27121d947c2370b01e2
  | 17=>0xcc881d38ac080ee7d2dbdc4c70cf8944fdca49d844e89772fe6de1a3fabca5e4c8c93e56abff5b1b7f302b9e5b0994ea5b7548c426c61558a3fb01be9330de92a84596e6c281b699c73ddcb7917ed7158c8378b6aa6eb591be8d84882a27087ff404bc8a9f81d0e5e65b1e04b290f0a28d2164aa2663f481cc688c89c282f5640f0cc74210527095ed9cc4ab5fb486bfef0aa4e73075aa5d90f5891afaff1e04061b95fa3870dc342fc75112c1337bece96ce5fdf1d3d6704ac10f1149eaff131c69898017b6b08027b6adfe3c40c4e0af2416855afb608be309f240e23675ec0210b6af5bf089b84d0b02f487d15929b136ca46d4808340a3a46fc6757782d02212e455f63223252eea49a0060b0a5462633376fa82c5e28464119e086d2d78be2e0dd17db4705df44f7fb1ad9821f31afbc14949b35dd7055e0855de99b90ad50928b5033a195a5301a69f860573876ae6a2ac7e86e048a2d6bbbb3847ce4352f5a4a372e90201690f5ca58d3cbe3700e83893ebdc93aece4a4de4e5fdfd03f763d97623b877af8c8f77147b84d2bee7bf8334c494182571f7c83e81fa926aff79e85e21d290a8dd59f632772d3277aaff887de7436a90d44a0aa0ba5d388bae21c7ce8983aa0d864c771faf9553574c5234f4f7455249a2201490b91cfc269bf82940f9040d73bcbff7f2d9614ed29703648451ee30ceef5de054e65ff3b1637c29a7634d2a3b16e5b10fa71a63c1d2696d26e68c2dec891dfac21a0ef9d6f6c86fa3357f9448ad88edece666d60253079074eacb1e9df93dbab14b30d74513e19eb013457d21af73e4a657120f3d60f8a0128eca19c9043a8bea9701ae83d8f25090087c727e01a921c5f2ad927f8d624fed8aa7f5b8eb73c5561ad7b0389c9f08ec0b89a2323c5296ba94dfd85e0b8906011840d49342064902dd3ad4ef3fbab65fd0c8cfadc10f5269693de38f682115981b6c43de7ee43ccda4358425c201712598c715801d1cb63d379cd828b36b60d9361fd0e71cc5eb2ead44ac5b1ce232efa09d55419512efdbce1c1192d65a32da0e3805412122e40df49013da3e774e85990f02e7a41759a004b63228bbe4eadc323fe455d358c7a7690dd1aff7be6658ca300f8d86594cc34eb4ded834649a52e51b94f3ba879655636b7cff93e09e60ee2d029472b8df688c310f11ad2c5788d61792f2b67a7e9a4fc4402ad950097368971ee88cea7d6e201178a03250a1c273046365e959453d7086b3af60c4437440c115524afda5ad36e40e2083459df7490ee0267a7a423fda5613d38900235c8983052c9627f32d762439c046c439bdb24641d3a400dd04d3d06ac93a82e5667e9c2b5e129ff025d7058828d18d4b0702ccf006a5fc214bf8a3c96d66391b23a3ea88f453f16b516de2dd0463bf6b7ab089c64a86011e3572d34c24
  | 18=>0x7d04fa8cf49082588056898517fb27a53f1c2258931d08c8fe227528b7b7144f76e5bcb94ca86103179a307b56cf40e65b0c712e0f6a97e0996388f2fc6f817337f095dfc8b6bf0a0f515199bc10178a44ce502b81dd706e94be720fdeed671fae1a180cb2af54d7b07f6142bae029bb07528b14abd6ed8cc91d0656609379c1d0a883604d044c7bbb3976419b1f9d9e1a51297d663c62a548d9046c4b88d4137e2e4edd0f693eadc506b7bf805df9783aa4f986877d1ef2b0e2ac59dbc8e589fb0504c5626dbfe9009373581e7696eda679baebdabeef49779d9eb47d0f8c1f5362bbfdfa55bfb6e9d82ada02f7bff89ffaaeac2e055b37a8cdbaf632387fb76a147c2abbe015991afb8d715d2acb86bd239fc72984cc4e72a03483fa2046a7e93ede07c6662ab419099312a8b70dc002d875875fce5152e7c96f1c6db3630a02f77c1df8cac5b8546905c83bf96ea80660d904c2faaa05863b69b342af0e64a94cae4c1b526c97d704590e2f160af730c331b015f36bb37a0d1c62375328c8dbee00fe70deb86333b9e6252ebcef68816308436eb160da6ed251a41631f49fd64e62ea819ec37f2f5c9e59ae12adf52aff1452bc52dd64810ce6ab6fe91f80645df50751ae15e4e289d7315342e8089cbcf2c8d59a4c637a5dd0a2e7d6cae24df02379b453d9d77a67ee81165dbd12cf54646d2dddb8c56f49da0aad43b16790cf3f64562419a26703f8d1affc52cf45c4d83674006fe5945f3993c919646f014aaec95d0a5dcd404dcab50751ab7aa428cbaeed0d960fbc779723a6dc4ad09837105665ad69091d08080246b2033712688d8905de0b47cac3058c05331c4fa87795dd3646d0a11a85bf3323a76e4e6e89d4046f6c3078d4cc0d1aefc67c22bd7174d923cb4e8b64ce85e9e18e9b2474dbd31fdd460dedb801059435714c5637497ad61088e9cf7a9f73b30e6a26b794b846aeb80d9eb780bbefdf230a06274bbaa817eec522e3ba78c1c34928c043c0173c44ecf544e2662b8a4a80d22ee16bc0fa65dcfd6bfe4a024c8acf744585fbce1934954088cfc38b51166c3e20209de26648f257212f296b9ff223584f0c9a36f7c4d83d1cb3b40d2daa285d7e09163ccd2bc6a510261638a26d3f9350652688b3175cc4e984c4d40ecfd545e3ac09d31b8f2b53a9866d07d745ff3145fcdd222381680cdaf88b7bdf50762ea5a8fe4d0c560877dd040bfc33bccc41d9c98b6b50eb6b1a567dbb68f4e25ea546ba1cd8acd25afd29654e5bdcce114ea9ab5e1b444d06b8d6087270916b0a653beb4fab4db331cbaa602c9e0552a8ab57457734cc47555f1b3e785cf5e1088f939789b21acc89eb0dbbe0b674e4ccff17a0be68fdb94c684cf6877d08f738da73a688f8f1eeb36714fd0181014d1eaa52d6acbb6a93f25197af0630258a10aa8e15
  | 19=>0x9b2dd28bfc438b23bc4e00fe46827bdaa1fef1298df7c5f02d3dfa95eeb9d5000c26e589bfb8b20af579f51c066c6cbf028226b9bd7d57ece5a2bee59ceb799e3c078a535b35d93962cd3d3bb21630d8bfb190260e2cc52de099054da75386de1d2e7130ed6540f2f8079c789961e477299389cbdcfde9bf9a7c35a7f4840604d6096f49d6716cff83c8066c72eb24905039a877a5a736a46ee50d1e1b66b87449fecf42a77d0ba47309bbe1cb797beeb295ca822da544c292f86beb92a5beb25ede24d8c1ff22783fb2511bf2f2eb35924ff4dfeda8b10137fe371d402e349523ef1bef2cf527ad7cad9778519aff837d202922c7e374a3b73af92ded943ae07265804d0566d71eae1b12d70ab4f381ad6180926ba9b7c612e4ed46c50323cd15540db43c1959c907dad3e3b4a98343680829623107db26d9d35a3b69889cd7814e9255cd9b87685d321564cc38487b75bac4832163fb032236815ccbb303093809b407b3f930dc3eda5c8ce254cd464a547a4e19bdbff016cf3d947eb84ee73345ef19111bafc9c3914ae1634a49061eec29557301a73c4ba13afcca53bba2ef62eaccb548f39387f273e3eabebc309c37965d402bbed21d88b8ca0a370001c8da6fa6e21a2aa469a6f5a654c6518cb72e0c8cdeb4daba2a31182c09ef5a769cf01ec9d08531544b326d9a392ffa38d216054dcdb222276bbfe88d1c32fdee4b70feb09feef4f411bac408293cc4eb3f12fa01930a08d69008d25f4c0ec203d590f5be2008e8d192d2657e4dfaecf688590f6e684dc37e737754f4903afe4bc740deac44102bef8f478dec482651ecfdb40659ae4c406e6a7bcb19cb15f026b8410e3ebba56a5d1937a9ceda3a4d0bcd9020eb4fbde0baff49d6e79c10766278344794254b37d2a0e38d7558706db161ad868792ddda16dd2d46a42eb63942d305195bcaaba29fe60d074e0a8929f808444c0253626cfe9be762d3f57fcb9c731a17362df8f5829354cb4ae73503c5163c7c7f273f9612317dbd92e13831ceb6a7b38c794e62a06bed5225417e79122c8b936d73d46654c54135fb6c94231468c99a98183b2328ad9b40e72cce97e1a1a31bddf8cfa7e7ea4d03e68f0e45db1bcf6e7f85584103851986cd18fc135ca5bc52e639f534e12209882df34a75d99164598805766b86ebabb34e1d5822b1fc8c21800329325617e78b3631f19e7e8be577885cccec775b5867f9c1d3538dbff7099095d5ae207f12907903671298d2ec23530d68b12feb3e5d6dda587104857fc37b615fb74965073fa704f46a3cf73f5d14b11b03fdf17e7b5f318f53e81a91298a92bf6371afe124af8a6b5a9dac1b8ab94c637434fb1c4e6961030cb540a76bd8e0b034561303f6a34dbc2319049aa1b81feaa516b4a4b65c9364444650bf8bbacbfc1829bc07d80f31599901
  | 20=>0x283e449b82201dffb133385d1f23337e7fc83e495237f23e1855f32317fd259220461a3ab78e793b905061ed84a5c9a268184935c981fd9549387d315b91dd2f370c7719f04076baba545f001d3497b6d6965b21a702441a3a4e76d127bca19868a269199836e075531a2751931891703b1852ba13c7064a4f7e71c492d849d823edcc51a51b9087ac6d961488c5b87e3d4049015bcae41ef19492c4f44afb05ebb76c57f4ea853d20ab994ddfa00ac35e782bef72b92c78ad410354bfdfa0c3c38b3282269cd02d212d3cd694270c10ba0f281d47564c0dc108a5a35fc78fb98c2103b6cebd801b0d60236203a842364cc9c1d6536a7a8c3c822f8754739c04cfefa5dd28ee1ffd4979292ac8a0497cae84b43ca6da98c3484eadc3e01a8d9343b55ca53dd97b6e1488db432349bcc4239062d89da6ca09df5cdc8fcbac153dffcb9a9e7a0512f100d5b3d80469468ea683acfa42bcda01baf7325d91d3f48de6bd63a99e182da435b4b931afc56afa5dd7fb8e19079110e4d46e3be00b002324bcee0a3d2d189086319825c82779d2ff9af0abc4ed7beccb78d7aef0d4927886858dd894da160a3318d1b86512f0884f21c9bea14eb78ff4c67fef1bf0ec7b57c05dd003a4a3399c494ea2a6dac6d776334b5c73d462294eeed3e7a4f279087b067f1316fb6c8194da7a452117bc44f8ad16078072a25eb0499cd92ea0fe91a47582fbf1c2955c2b5c43a212d8ac2dd85f8ecb10eba95847283ff5c222d664db28acff3afacf45fe07409db598e283546d3ee6d1c4913578665bb0d3e82eab1a43a62eff55932cbe886cb2f49bd36172e361625e721fcca8bb946cc39fe30ebea26ff12e1b27f1964e8bcbade560f3c691b51fec65e46246cdd1812ac5ed0b42256454bef7df1a2972ab2a063b3392e2843704d0cf7875595f1b69e0625b03afc82d96aa591e5d843b5bc2d122bf6d125bffa186578ebadfc17825af023e0c591c57342b1c17f16aae977a8e28dad61acec500a9a1965cc5aa102d2a5cfdb2b4e9449e2b2c39ece90280eb077fbdf7b32d513c2dc7607e16b6b410650599be5b738e0cd129e8c856f2dcfd26b7782ec48463288f0d79ae9d2e2cb0cc2e040a3ec72df8d9b5a82bf19dd23100a5ffbe2d1b4adefefac21b214d8b106640aeeaf69b53433b2872b891760b01ad04b5c6e1706605afaced8383e2e0d748fc506f32516671fd6e4bb925f12cff99f65574383a63d72d7e2f01971b3f92d4acdf9c2b3d5994548c076348d1801fa913d3f861a2fcc7b61a199166408239bb1b16242a0917a6add49eea18760ffab12741228c45368deb79aec064881d83405eee3040b510ec1787f1daac25fbba4b6cd3aca8f267c4a1717956012083520017023d8644211fb664f601a4ef8b6aab4ace85d11f5daf6232585b23b1aac2b69106ab
  | 21=>0x92e796732bf8bd214279ec841cef6f0097717c0708efdb4d91f247cd9f5c5e0a4c0467c14f98b6cc6eaea64b0e85956533aa4068295faedba48471a3e17de07b4ca12b07f44e6cd88174b35f6653b10ff57b74e72687203e7d32f5378c2903efef49c1db9a15c22d505f5a798658177309897e20c4dfbfc8002a07ae8332c3028643c2016c9f7930fa0aea61a5f721c301a4154c1ec798b049e3d286741c28aff2c932242acdcb04c9e43a5292f9c12cb9981fcbe580b2251e5f672b8c9afd2f9743719d3b0495ff676896df9edab146403813bed3139b032d862549b2810d4ded57f07933a823936611acc9abe043f419bb601c9b6678f2bf55638a02ff531c1bb9c4e7a0f4a8e291309f9d536c4d3289fe6e90734aaefc9e475a7f2d235e215e01be452a9d11f97c1edddab60ef63d45c1b8c4ce4ead170c97b5db414fd26aef973f62b3efa72cf387f9362c334f1a961277a2367050ba6c50b6cd56008de7fac4b0a3bd16f79c1556e5013e0bf0a57ab31a7d927368150653d3e2df763738ff15f606c87bcf849a77040ca1705612fdb018130ce57fc6220beda4e81af8683cce09bc0cc76de31ecec8c932536b2505cac7b8fce00d3467eba994d0a4b678729c035abb4b8baeb4d8b8ca01951fd23128d475c05df29a240b2a13bae07c177744fceea5fb36ea3c9ee2f93ce6895fe26ed7c50ff1e6651872af505a96012790926d2f859236c2b21dfd1504ca463652b693175d216a6e89dbc7c0729616b958992594050ee299f7611276ff7bc200509956124bd697de4d50fea0c3953f4fac9431fcdf198bcbc94e17c1c99c6701f5d3452745c12c4affa6b59d019d8ef00cc28813def571da96793f766a71aa7efe65c6001a4e868b82f7d2097e9529746f7fc0447e368b15abac41fd311953a82e10ce8df07b7a93369a26ffac09046614d22c02c6786f98404091195f5bd071e0562ab6df298ad11c9445e5352779139e10f5c0991aa34aee2c768104e40cd5ac0e8f54ab765fdefe75c486813faf78a17d85a18edbb503d0817d07e934bf1442443b81bc7790662b6677267f4c5c68ac8df3cabf662d1ec67f8c21b762603276df66990a6275963b31cd7eb70755266b396207ec4fefa037d5d500e0774d762106d7ae90b85c37c6c4e568ac1595892ab0f0782104b0e51647b3b826eff5abdd718bb45d1389ce8b1f527217cc5da80c06e0aa2ac46e7dcbab72e8c0a545d72f0e19e90448e953906327baa62f52b9c6b9ee122817cdd640f6d06935a18bfeb72dfc6930751d924af969012352747be4885d3d156bc752c7929a4ac65e633e724ec8b751c4d0ca1192a33cb5d1223629240444029d92a8974fa807f1950f47b78e139d4d2037a872d62a218835558b1d57578a94700009a8a453d36e62db013e42dc28ed370c4dfc378b4f7c16c10f
  | 22=>0x8e6053131711a5e007dd87d8efce8f0424a4ff4540f060b0566e9dc669b6d8e58feb94a53f83096b6bd001b596121aa8fc815d22cda1924d35a72baa44f927601a02443ce4704355f43ef1169c5e3bd6113cd813c402c93326c0061fe1560a4999faf4e5ac0b5c7e3713195d23b2dfb0a426094f5719a3d5ac742dd68d76052ea40c951bd79c32e1659b1b548ccb41bba54ab1f6e01280c2929f32803ea2b350ec4a7869af752c2c65dbbc93fbb559542d9e0442a881a3efe9b729f03ffb643d104db213edc19d538da69066fa0653f657eaecbca0aecf9f0a4f718c4c5d319f7fae4834e85c06e48785de41923c642b49a6e3899f59c7847d12e18f8a73bd315fb51653e6c7711ed39f3de86b901d393470a9081d05e1b32b4a975de51e7bcd01ce014cf11a6b04e33d4f2312efdfd8177d2b6baaeb2a408d85aa3b6c74e4a3a807254b3bbeb990e8c0050d9dc2a51f53ab554b7ee891d1684106b01030d7ea043f2922f0846e74107fa0f14f0a328dca3862063f358b71144337de426a7f0ecfbd83456cd1066f5e75ca89ad7e6f35b2fd21fa266a3fa58fff2c356ca271cfa3869da618da524650bfd030f4ea8041acc2e3c6205511ebc8be6b333064ce896c62d6dc4253051f04010af8cf1d2343978ed2a66f8be1c85c6b1f94f63ef3ecffb31eb5cd381736d41906be61c2afbe013027233743d46690c436f469b1d5da58a4ba1c375cd7e4c716c47b0ec41045575b1b4b8c8355e7b3b3ffb180914776ccc6b6228915b86ec7a409b9fcc29f8c5870ecf3951a1641d0203ec77ab7cc6af63be2ba2ce70b42fe2c28579bcb13527489c52494432b6a8a6841467b4889f1691d7a226726befe71f9df5a8223c6335c96993327f554828671f59dafc2e7396ea1c63a58d259e6429a30170c0040d47034f71c52fa0a6ebf78a5148879d7e236b28ab8d36e50e9f2df7754d5f2da136072cc851d977710308ec182f5d859242c83c4def1c451bead08de6d7826ddc3880dd7520a70e26a9ecf521c578bb4a1aa63c2110a0aad9460539f2307e4e88a25e7906b01c3996b93f2d3fc05beca9910b6ece4ca9260117fe632212481f104a8ef4b8099ba2deb8c4c38ed3718bd73427fed3810128ec61851600f835db334aa6b098dea15bd2ffafbb3eb1ffbd0703afe42bd45d1d3870cfa2eb90caa3a4ab02bdacdb3afa889a2820c64db655ea20cb1c02ff6802eb314449c8eef05575a299c172351c758b52943d6e265131f99dcdf54d8612f3a8c2dc21390d963e4697193fbafec3f3c08df94b58cbe4b22bf3bcd7f7b9cdcff389450516398733ca32081f62a4ef371bd617d4d13d3d60977fdf39f97da8b06803d22998302fb02534c3ee8425813aff2e39be65e377f6b8c23be5c0dca1cdf7f80fd1acea09d29209c35e035ab696018de3a84a81ccff5f
  | 23=>0x8709836e43604f78daa67bcb60009d979033b9d7a09d9ec87d3cfdd670efb59380eb364852a1f862245a25978c1a02874b51b3a9d52caf50c8556922a1d37126bdb2d1deeebdb355216d256530a7b5c7e89c88edaf5dfd134a05141c117a93ed74daf4426911d467dad1c467e49605ea76f98123a1667b3d474f8e243b24c1f9fb573aa4074c655644ca19f6fcfea49929c20800a39ee47e9ed5dad07fedd1aa8943ec1d069f136e6a4b1aaec379916fa8cf900b2cd196ea10e343b8c750049719681e4cf5937bd8efd618578e4d9b1ad192c6e7e05a50aaacd7060da85ad1d05d917bf5d5e7b8540a403e300b6b591d38267ff8773951e18649c2073e213b71a69ab339410958996c129941b568573eb6503df99cf8ec14dc755b7fb5d6e27ecd64cfeed951d1e94b67eb3e97a7fc34dd1646bac7ccbe7b1fd3a0e16ce823d0b8918fb2846c834a25dffdc84d5460cd0466b4bc61310cc279ccbf3bde174c1eb4d221b01df4b3013700cfdecc51c284cdfbad2b0cfd1b8eeafbecf8acecb35276351d026e73418c679b0c4348b51993557599b8d045cbe4f91390decf788b7b37b55d278fde0dd16a929ada9360b1d90b8bf13021ea3e8bec405dfd52897b98ec0cafeef372c12c8b91ea018e2c7b76121890e69b1b3c7fa8f309d301e2a343acc220b3ef07b5eae2fd9b13274b2d0e64cba7b42941042d574ceb6fc0286dcda0595c51f105013d840b44855174f24bed2010133d1949cf84160734a2a000f93d78d54fb37405a20f1dfdb809593a6b18bf114439130f9383976d2af24f3e23354fc816d3e3f7fdbdf5c851d12920eac9feef9143813001cd08c9f3fcea869156a7f094193081060e5826654048b478ada593f2e4b1d6ad8feaa6fad8588108bfc058a4fc583dc6d946e451d5a56fc763548007b1f56383e1dc3384fccee1e16295022b77bd40b3d0d9620f2d252e8c480642d3919018c8f7640291c1bdd3e960270be40fb8ff3c4a4e26154c482c03710c71804a20040279ddb8ff6aa9578f115993cbc2892ee5aca3db9efac69c0d8b788ab0295a5ed0697ef5e1442c2fc9703e277c69cbe6861afed08c2df4d37a10fe19ade6d27fe3c1254abffc4d147e5bc6365e7c2ca82e9648397412c19dfd773372d6894b8133163d78432574d40a46fd928abe91545153a5e7994504223db0d7cf731bcfdd815b0ec2c21eb90e240a1aa6afcfa41ba1d3d30da142b6e5e3b88e611e36318262bdff0b77cbf9c4248b1b7ccb3d7128b3482f3044417233c9e09903e887b6daaadcc85bc873020b467831c906349c7443adc75bbfedc14847a38aa010f1550f9872b2f40c378fd354fb28d78c77210d2602fde77e11b0de9735d1200eee3813c821a7f20715aa684903df399ae77a9a83723b7fa79bd9c100a10f78e92f1ce07938468ef9f06101ef
  | 24=>0xb2a13264877f08796999cdea20a5bc9f8eabab3d3d7e4a1b746c78599baa0c992e436f8050c1f40f8906ef724de23e5b30a3a55dfca3bfa6323a2b43cdcc18a353fa3c711289fd0872a0fca28552a465bc4409f70d5d17f033dbd7e0930831a98df3e73e7c1ee1e750b89ebac8d0d14f4c3f8fd95f285bc2698d785bb56c0bccf054240e2205271c67d39cd92f0e14342c8ed4dc29276e5c234a5d763462357ec67033f0524aa3056291ec46d4d0428ffda85f4d2a84ad99cc4b77defdc95dfe78a3f3f1de8cf3ab42559ee627a628788c126b2141c56570b93c2c4ad9f7c3c6818675ffc76c845b8a022bd4a20dc9a4b89efd9607f0575acbff4cc3b961e58205b39af02daed039175d2bd5d1da54617bcfc811b1669636af8b8d82c96ba9688ce95cb53bd97ee01bdf712dd26ef9cc86c96034a326f13229adca1918113a93f7fa6c477e8a460963ad6dfd91829c823ac4b820c819a4bfa5f4c7104c864fa61ee346b4e8872a26214473174de76ca9a85e4e6df1a4be737a38bfd478a1eddc69ec9e2c4174dbfc412344b7dba37e95cc5dd1e79194b6b3821a1229ab364a2d32525a9c8a1adec091c54210141e036b58d520f627ad2892faa7d9dedc92a754b78c9f3a01b497f531bcedaaffb6efe915b3121750c0541c7dc386ed62a923db08911584bc868f641e1edfc16ec0465071846d0a28ace11521f57500093dbc9a5bde402e65c56464f8cb8aa6d8aa0ed590d99e45c49443b60bc98bbc66fd93edb587074bc989beae08dcce953044c502ab698a5d6e55f7a0da757b7e85de29152235870d3927481fcfabc7865c7cf19f8ec4894570f92aa21169e242a924603fb5999815a9744f47fd0c11779d667a044b32bf9f3b3df76e2a64dc88791600d6b610f5c1c291c581c3900054f287985cbe5bbc872a496fe62ad0a8d09e1150098f8c2bfe0ce8460ad064dd558cae01220f8d76eb13e2bd4cbb4a0db8de9ff9faa9f7cb727115550edecb46b10ec1426ad4a7b33beff1459bba1335c8ad069014491f69bfb45fd5125bfd5bd443c634763476f118833a5397402d4fbf21c6a42cf0b6995b64a8d6e0117b88cbe96aaa6de296d69cfebbfb70a024e1bebc2d337f195fee82145c0bcdcc4a813004aa58ce31d14199c1fdc57e9fcf8a2f6076b9d4b42f82eede32e7802eec3f3331a0c372b5d4f829d8cc3f824c4435a03e4b68d37f2563970531c939ab96b14fea3b52bfb803d0e5fa2e4fa3d1735c7cacb7e2f5f72d169f80d425d65a36b45b63b1f8a5781aee57738a1a007c20cd87d95872d2db3115d96d70eeb22a6369b6f20fb842d690d72f113e5fc0367dee59c43917515c3a9a7eeb94639b4f35637fd8b976e246dc6ed18392c0114868c49217fdc9998c60076f97466d32910f82c7018132f3c6a79f55a7501b952e6a52be6c0e41b
  | 25=>0x6ff4b23aeb83d34bd52fdb63681249dcdcc47a19aa20343171d98d6d540925d71da70c8e16aaa81167aaa12d58d668059c719bfaa1352de34fe61fa6bd7212f616f0163167e2ce44e299da7e5589233a2c188abaf4e7826c6ed96daf40b5d9b94addc2581e4699db7f027af27736b99650913942be36b9e34ccb41291dad65e5de71749de224b27b431cf83b2105d0ac96a5a142af6e098b282bbb3a358b5162510c005d8657d8a7e158f4db21ac237d4d295e248ef8fe96e39e7687971bc53002f8fb3f7853ebe60c7fdf0c8abde32942a158e394f163cc0dcd490c51384d463c937f8b748460a299d2fd635a5a2d829551912e6f67ad140eae8c7d097ab603a9f6711cbc746305f9dd64a4c8d165189f18274e455650490ae5e09f6bee3022d4b20bd3c3e30b40f0e701830d24d98a97735ea60f3f8708847372fc0aa00e4cfbe35fe197a33220b83b573e4955cbc1646b8cf0a45e4bc366b2cbec5d15fa799efddc6f2d05cfdd420cee8d64bec4cf7f69719894bbb5f088bafa982036ea273b37cc50db3ad68201ad304725a82b486da36a2c56880c290aeebcca934cbad08e6002c8399b534cd87b8772e3278fcc15049bcf8e2a63ea1093f47ca1c93f201d66a68522f2c19210e2b506f034930c6810c3cd938eb2f7956ea5b302f29c8969a6da9f3ab8da0d39a06bf7cf6307ffa6420ce1b449624dae9d65748c564eb60c8df919a08c070664740e37d4f62f7cf1d8620ed18da1b9fd1410ec5b34b988c8ccd203f47f31e4a783443f4842142c433cf410f0a08f103a741fa2e43492029d6e59fa4e196cce7198e4d3bb0ba1aaa13b70b35214f3eb0eb6713fc6bd85997cdcae4b77d9fe1d12697b48fbf70b1850fc7e8859f1898c5e5b9a57ea76b03235ae951c25042fa1225ebcff9e19cf006bd510727852ed06e6dd6556a266c8a1dc335e4c699755ab20fe8e0147f628ee7a171d5d9073dc28c2e62f9d1c59092da0e2e449190272f06245f3ce651d3ce2664f6004a9ff985ac5c7b94377452f8abda10ace299dd98c860445cebd8ba2b7a51d48e8cc967f8614a2e0ab30322139a086a5dbfdadcc5d612c5cf8a13693258c51c8b43aba63e17fcffe1dd1d67380533126819d23ea3cabaf0e2a757434f2b117901e8b744d7cac4770e93ebf67c1f77d2f5bfc39bc06e61a0aed3ca53d394f1c279ccba64cd364af9264eaa232496fac4651f7b4f7361fa40b8dddebba91552f3e105f04bc7162b6ecb60740095c79dc14a9a24786e0fdc8e9a8d720418ff1aee1b91b3d47ef63455c07882cbbd16e71edc7032278730fd7d4fa370f554607c1c2aa353c713df088e19b5eb13ab1932b717a064c29fecf948c1c25081748beef0a54be2e49ffe4b1ed6df414909e4e3813cfd74ae4e1304b65c0c169348dc550e3bed9890b5a09a202b77e45302f
  | 26=>0x151bbcf3f5fcd783176d80351e7867da226e401ed606154145a581b734bd5a7b574c976211539cb9f877845c8b01e5ebbd891e0554c0a645e4fcc6d538895b8be5fa6f04f12507497c6fadd3decec2c4e865eceb5cb0c05e5d47f592edd24d88bd6b5e1c9f5921080ff956622debe7d6cd5b5f7321311abe8aa7614bcef0b3134b54335454ba0a363b10e8e555acabdd513502c302341f8201d25976077695815d1ae3f507f95176433de78080ab5a0211644c7ebf89df5a2289e88d22296e0643b4a3ebeb4b6f2769854af01aa5a640a8ef205a3853762210cd53474cd9f23a50e31d22c51c31cd988db99601255a0db10b8de1bedca8906486291241b7fd106985033e5d13e7c6e055366f6bdd1f67b0438efe5a802eb3e0977a63adbafefc65e71bc7da80b63beeb3daa0c4ed08e0952108277c16f1370677f2e3baffbc7654e8eaa7f642b593251f47ed17ab7fa14f17ad5806f2de01d5b6dbf0cc22044ff5ef06f5f64ad03ec303644b406c8a7bd0222527edc6a5b58799ee3e84b1980464b9980127bf8f2daf6d24c7e446500233b7c97aaeee6c50ac288b22d0dd47543716d36b42de1bd9e60c11c7c5045c8794403e46dae0b6a6fa5c65807146af87f9fd007185029731ae0d78cf309dfa5d42856854ec4b5f641c726f410d72e122381ae29cd1015ef0e53b5e455a7a7045559c33df76e9d677f3f2e2328c780238b78fa7a605c65c0bcbfa48a439d3192bddc0e61c4112fc1394713fef4903017d0075e6d77b4e7f0bd3ba9f14a3e5f852b15c0ea41cddbc67b988a8fe667ad46a3a889596c4f35fcbe2387e3ee87100c0ad477d758a28ee5fed4f3883b0e3237c72e04b8420b1dfabf00a4f6b3961830f3a901fc35a33271d8450412d90e282122da04db598aa9bc9cf2c78e10a8247e34157f7cdee5f3409d92dd5e089aa780f6369bee6d6f989699fcd937fefda3b6fbc85a38035ea6da54046e30b39c4014107e719da2c66f30551a5b28e59f8026b755c5a80620b273c1e9f2a1504cee7269141538d9edef2bb6dd4120272674b04d6cb49d838004d4f48a81dcc499020ed69e8e2b0c6b97ca2b7606fdc678aadafeb5a556128a77d25eee8612d6c34c3f7bf399c01153169178385e6b7c3da0c4c575283cfb9e0c280aab9cc506d8d4d2c41dd4e989b59bfd967b7e2887970f7f87bccd6446840c269839a3138d3665e7e21c637a9230150921e8fc071c5a907253ccc194e159a1f346ca4550e2712e2a890266a62720257ae571a6fe000611179e51e9818f81e4ec80f54afa701d5552cc10287b4c85c4cf42a8de72e622f7d7c15dc741ddb48a1d5f838266842e2bb680be94f6397d90c5131d66b385da0ff7a01222e129f7f2528e30867923c0b207f2dc523493fba16df1b1190cf54f15eea25501a639bfc0649c14023c37311fc76
  | 27=>0x3bb5d5a96c23d2f3142cf9c62eaca94535982e06ca46774f806a6851c2c73462aec397e2038b5f4082afc4e4da7dfa19e4925652beab318ddd1dd94e445c1d9a1a6e87934d010360604deccaca76e0bc747cec00a7e9a20e0e39f34d932fb044ae7b9caf518b290dcdd19e0cea50e7b82c8d8bba7e0cf46aa8f0f3c0773449fab8125bf43037cc4017957663a867c575e65b9213561a1c989a97644ef755bdc9afbc7ae844b37bab2512751bfa1d216242faf92dd7fcc986520390be45a137fa4e53cbe0855fefc10212b73175d284df760378dc2410a95d0fa6816321e3a1b3cf7e9b117cc7252c66433a83a1adbd66003b8d5403736c30631eabca69bdfad0b4dd0ae00ad8342ee6b1578e841d00a70c2f5a89eafed3c526e3fad33f8700a929885a06d8239dd59d137e508c816ca0fd6448dff23a9d8744779b296da66c030113738a4340f084b9f87a3f15ba2ade67e0b663cd9c8a3cd8db20f56b5650b85ee191d7e96c5f57db911dff06e47e5044ffa2a3fd5a78920896c6f090f3e2dbb01b99ad85301e9ed37f12c083b53765f315aa0366f4ae7124b66535aa0f6d7b4412f0e7e3f7575522d6d26be258bce44986901435644778a1896be5630193edbcdb90be1c5ae899a283bc822414ae823d8edf06f38bc2ff36ea57911b60620efe1552a2ffbd15efb316dc189055d6beef2a6cd31cdaef996a2f7faf255297bdee2e2f908b2a7a228dd87ee3b395b071382c9ea955a10901408399369f96ef652701de6635f9e6ff21bd7890c01fb4ade571475d64cbab21f2d5d43ea8446ebdef0147d7bc5a19bf84637d8e06d9cc003bd4ebfc92f47c5eb3619b874fe0fc30f5200cbfb6f3fe82fa9622df949a087299eb50f7d6945f0e11d1135281541b3dcbd9c6eb5a8b13224ca48b842b7a3df0f67648037664629a2cdb95327f6045883d844ec9f535fc3fa645d338094366b3c6d4be7fb0158cbfbb08d6f2f4e7742597ec555b795d92cee86bd65124130caf3d5b61b70b8c9e5f1041567a07c23f5910dc019fa0d1210bd29845252ea4696fcbcdd8a433e13e3789da2b77cee4f028fc531ee3bfe1739661fadcf91c55ae5c7460a8a17d80cb1e8e4873a330e934e74c22813827b108c0e7762acc8d25948f159a60fd0feec3fac8a91db70507965fb5e482951014b2a1b94e68dcdf9ed23681708589b27615771a9c4395bd3d10660e44fe97ef90111186a0bacd6f2b7051237c93ea93c03cc127935d341eb629ba632bdb16f70fdfb086dacd9ed8c027d8b8a36ab845b9620fa4f464fb23e1fd5c2bef14c0b93bf5a148466ce3a8df6ccb03ec402e3a0e0c457d019d6e5cb482ffb96db6afac11e33cd75af3e134dc1a180b74106bf6f65c09183c9765c63a7c2c464ed865940a4faab8f3b76ebd65c687ed904eed7d5958063e5599193fe02f19
  | 28=>0xcf628f55c973c48c823a481d73f579348a49433c743fd23a7590b4de686576dd34f93a046e2f3d63108f41a9a61e5f7dce0c0107d0dd7eb612430f61732c8a1e713050857463d3a6364a082bb044a1e00841a32b2a22b807e41d351da415b0fd642f6088e58d3f8f22cc9f73a5bc7acd5f0615943449422ebd1576dc110bfdcd21e6df9a8ce1d61e03e3edd1807449289ced3a787907e9ca71a7e8a61b372fbeb8d839b519381052d3b29b0b12c87a715f26db20e6a30998a9286ab7997d64e9b36bf854afe411a60cc78488e473d4660d3fabbfbd153f79181a990bbe56a0c0de5a990f4cc445c8236e8306eb07dc1ce4d6da641d2835f2f5e488abdb78ed2a7864b9d937b304fb157e22658a660aa79fa73a915fcc3e265ec02365e479044ada5a53476a5a74b85d767055445921c5875d0720fd711dcc62f9d28dd9b2240bc09db35acc88916a969b11c9041960bf4343a24dd88f690655a58703bf6b4cac4eb9fb0105258cce4640240515a73f7fe4138775382f85c5ddd5891d4e47091d298ca599492042cb6209daf33e36210ea407217676f6651976be125264ee2ef14fede72d84e8574a2e34d018b78e34a0a45806edde366016699f131e05a7d11846e3cdef732483b6fc909858e63f0b347ebd8948c8b99a12cc5372e10572b017980aef2f99089ed45d747bc8ca495a26a9071ee15d18ac53cb1be01216393b0bef0ce8a4330549513f3e9e68058a4c3912cf5943ba95047395fca1c03a60fdbc84f2f92c6681f17f6006eeb20155ac82f11e042b682a200142ad27d52b24db716e238274a8dc5b83856fc3ab2b51fc3fa3cdda4f266c86e85ae5ddc9bbc0ba07c93e037ee1a9063f808f422974b6045fd8dfa199460f01cd8fbda2f93a78b1d7b36a422f1dc5246877b7c21c7cca3c206db1d4ed63ac91fc3e4efc2707c11012790c548fb6db29fcaccc5fdf2f0f94d0de8e0d20f7b182b85a8ce90830be62870be00e49c5271169e7e1c9d8f443b42763de980d18d281afd2063bfc3c4a418476475f7660a44ecd0b886dcc5aacd2a174d0150328f642cd1fb810f491254a57093e208cd52451dcccf325c48863ac64f3cbc6109718bb980f7b8d738740db42926b3b265f37e9b22439690e6d13363af0154d083ed006c0ecffafdbee351e045b130593ba76545dfe8b4f02e046d3999f79326a72f0711b5c3c311a69f9dd53f0499edd25df20b9b0a65c07d3c38b266cd3c503b2051dea39ac73397cfff2395faf76830f04e148822b0702060c2e5751f56b9f5b318aebc2898e5798d0ddb8cb99b81fc7db9891ecda820d10c330c20f98650cf851406a769e8e23d6d2efbd9abfe595810c61230ca190ceb4d55ca0dd286055096d9a8fc15c179fb30269cff61fca5df44c86524d8abb4fb7d74e360c9313d965d357a41753d86791b83bca
  | 29=>0x9382bf941bd5571ddf20265d5e35b3e56cc5771ba4016e1a6585ba5f1310b20ba11f06fea6225e224cd4e01928940f5e24421a6b8f869b919df1a30820f1a84f423cadecab088d65f48a49becc7b94be7443fbecc5723dafd9ccea31a176125e583710be4cb2c428e05b1edba6116582880380e442e627bdc0c77ea6634e0fcdb939cc6b07544f7d6746f60fe8ecfcb6890997c88545f688604a3a07ca7924012a0481adb7e5960f6374eab1484163fc9e74fda9440d797d57c9ece169a5ae1523b79bf170127cfc8eafe6cc50ade542fc450a67ea175f12b80f5fb0eeb00d325035459158c191e6cd1ba047f9f7719f32500c64c68d0246615e0d14cf7c7b392f74cdcee3f506f44ea970c060be4351c7065da1d7c4e95060cd34ef1d0120f94eb9491b8234078466b8651ce20b0d39b148d2f43f247c010b5dbbe6a76ae15773f7ae3be5c98f4e21b7fdc8f51581e6dc667375e4aa0136d19b5164d9b8e3b3fb79d596aaf36554ca01abb0a17812f9d7a54a63ec772dae5494e2badd78051ff0961c4fed677a3c3984f9cdd8119ac013054f9d5b0ad7ad0b933bae7a1e36e2906b01486bb60d62b75a5b6daa66dea8ff093505bfbfb08ea5438ec6938c61f71842dc883254197e04836ca37cabee049373a82940a1880ccaf42d5f6c399f1685fb1b9f5e6b347ed82f496f003cfedf5137d2d462d35fee1cf871a5467d405b92953a897bccb47c7369d98d96c8e969700a0e5999a6615bc211da1041522c3a64cfa632c70b2b7f76903de96140ee7ada750e9734b59d350f36f99945f61885f6fe112da9779e9e1da39c1cc4a9f885473f764ec70b03f4f74b4cecbc1b38aac0377c6e7b0a8e0df9b91086e53cf97d305a24856968701d2d74800edd8a81ecd3b45efec5b2af52bee27da6963aa001ee45e388ac3b30cb06ee67b52b93e1fc41556ffb044a30ceabf268af38cf13062828a374de2bb0d13b199e39f70cff21a204d3b1fa2787f43f1356faa18a1319bcb02b34594b510e8faccb62d31e005c7fb734a0d487afe8ec452b6f2d8bd9225533ff78c1cfcf2ffd76f58b6783612631ee43f51603a4d0a6cdcfcab336a20050013703336b8f64a8485cbcd94c288f08b9a8a757243d824e8b074711aa22ac1d8e10a6c374821c6b67e99ecd1f56ef8823abdcc32e87a73177846d650345a2ae9ca87d8561c0b696536598c513ecac8630f3fa8ecc303e2aa3111999f8522137ff52e7e78b909081c30339e61364581ddbd237a4b9f4abda50f86924679d359143a37fdd3f38ff291f14252ad3957965b136d0b58123afe1b122e3116b94ee43356323b004bb1d56778b27bb8895bd6bbf9cd594078ce1b89ece76060459edae68173ae97bfb1848016c522d21fa85301f0d08a11dcf9137beb9f0addc084f39c6ec000a026ea6b5823a49cc3285d5
  | 30=>0xbce692c1445264ef03fbb61bd050d3d68201797e5d4beb71e44b984e193d50f5678b8d15e3b05acdc5a6219a9d54b413650cf6d168cbbede95f381ad3eefd1cdf990bf38e05cf15d01e013b9a0243618f4ce6fb1a1de6d565be0495fc89875cd92810ea357103ab8246bb1407daac3880f7d825ef607f11ac32b872ca8693cb3cb3e9b2c081a26b014c0c1a99b204513f98e14a8f930485ac529514a827bf35a37cf95dd56454da0fb98a2bfaf6fe3c93f88342c29114adebbcf4a17301040bdc5a2f5301a139e2850a1d72d6a8b90ae3d8f7ff2083cebf688d0602f8b616611c3d409bb0f813d5a07542c6ba697e6c2cef2b26e72b676db7b7e8cbfd5d9e84abbcaaa24f8113e6d72db3ec9588e072706b0731a8019b6ecd7b7ffadb9fd8454d226b5984ac136e4a574bed635d1996ebfed194bafeff72c7a6aff5e6b8a3a8d96cf5863b8037232f23d94c0c1402d48fb229a446e0c4b743b13d75f5d479be92d02e9452335714119ece24ff8917fd76b645d9ada32c99d5df2813104be3ecfc377b658cddb7b1e3721157d83c863732eac1301894f9e2ca5b247462d443e2b2527a52ad6c939a48c99d04ec801ad55fd9b2738f566af00ad7f24df4fb2bb62575012692c84c8bb0a69d741e87cbabc111880d0733459f1363b50813aad2a94940f66af723810c9caf09b42316b321b7dbefcda936204dd4ccbc94fb3f09d019bcd6e074a808a86a50c3e8d43d1f1a529f8ef88b80328d2550acaefc5892b12293042687f37ce8691958a49f3c43b155e65471aea8c98a808999643e1e3c46c167c72c0b348cf04dfbee5886156c2bf0315582ccadcbe6e68cffdd59f62e504f493b13e7e136cd960d5855a459fe417e2497caa6e24b8c423c3eb7294e5cf19590978f5e645280dffecce853913065694fece86d22a9872136955b0040243faa667f2b45479aeda4b845c54f2ce3530c1e586f3f1637c821b5353bb832a6f41e3db7d1c07c984ea48003c657e4c02808999a8a2ed473a25fbd27b27c191fc894ea37dba8439deb050f10c65a2ba22014218b74ed20e15d4cd49ccf10966cc5263149295915359fb5901a930f2bbc8f4bd36f1ee05cb45eff1eafd89bc0e11b0a0169024591ce34bbfa44e1d65b4dcb12f8e1f95899db207b51820927e22e60b435fb9e3d5f6870e7031bae9ed1776a7925fe2b81cf61cd0f0e1ce09b18e189c3aaa683ce25809113bb1372a971b7e31ea9281ba939eb0919a3b04551533e2121bf35bffee21e112cb74c20c4e400188deee5e56480c60b9166413bbf5f5311d592265232a52f0c6184639a378285f565c5ba553fecc5685de8e7132b418b340fe66f115e0e04ca2b70d6b19634237f0a88172af4753207d1825059037705f2f7ecc968bff9a7b6da8fa1f4bddec5f57a904e7ba7ba6641eda8e320fbe4e7a54
  | 31=>0x8607ec9ca9680fc21bbff3821f089c5b61aa2172793103b83d4559f0bc08c34802da1aba8c288d44bedfd4153bb50b9b938d79ce3384b3525dfdc7e6ea573258bc4d90c1ba30ac5d799facba04f17214310f5973f009003559b2a37e349c29a4c10cd373eb53ab8cd706c3011c6656fd481a877d97c56034fc3b1710abed88f9992c9d740a0866f11365310df3f0819263faf84b7003316acdcdfa092e5a3ec48cc2c6be72dae523fc216a08586f79eaf9fa003d8712d50cf99708c63ea5b2b35d7edda771626253711d1a0ca0abf90f939147a9d92e923a2fe8e01664d77d8494587a4c8536977b275487032b8e5e01bdac4b27e8f8665dd5d09926eb6e5188e29bc30f00a926f93c5a3791f653f562f0f402f4ff7d036a81ac2f19443cefb46fdc55e9be02a55e779e5529ca6f42fe03480e406d17f8226c2e7de446f2f633460fb7cedc184e2eedcd05ce691d121c420983c5595de9daef7c4f11712c699566e1f2d10ff786f66ca63348da0b92ba515739d70bd1cda02ddbc86e527a20b2ff358dbd4374c87f1a13bff89a07cfab17705c1388de2f05e9ed5a7489e864b930bdbb072933f9e5a3bd00e2fb520b4d6207b15f8d877be2914c54865932a3219d8d8ab2c02009541389275a733f6cc4d467c11e6d60b7f3606f093f8baff057bf23d014627c2b4c1ea28e6dedb758300db79711e3091264b8c8ef7700eebd5436965c32b1bcb468062644808a3b2556bc7aeef9af34174663d72d78127ddbd9ad482b2fe08743761426d26a587053b714024adba83e6360a31e196160015126fd3b02d8885db301e3d2ef086e7e07fab2d211aeca8dd0372347cca5dc426e24e5ba64e03ed71e4b9519a360cc232749b7b36a7d9dc290fefeef83d10ddfe911a26df4a2c37a53a033dbb8fbe8f8fcd5eff7e47ecd281ed7f1e1731caeaed16a0111b277359c734f6c028951e055de73a7c498d22992c464163147affd719f4afd1ed6f996780e2b6dfc4104ac2a37ac43eeb0c8be780abce9ff7b6fd442f0fcc0b66fbdc8b25a38de8af53f6d0930b3a5629769936da229c9b3c64cd0971cf4e309c41d951bd3c22dcd2bcb75904cfd56074458f5eef2eab403fbdb1cb1b3b830c22135e9ac83d12f60fa066b514edcb74dae3317f1862b793f8354c224d2d2b98b5d4ab7bb1a94f137ff011ace62b89cfc515eeb4800d655c3115a13c38d669123a09373148f501f7076f14d847f06c7e3093831b2567b2b4e8c2e753ec20d5c1820b6b704841086bf41ecfa74ebe2f1047f5c09b29a98606d0f0ca67813490fea9b6d08d054a0e2e38305053685cbded39c37cec7e68ba1d0ca7e3c2e3d09049237f79531ce67a4caead643fb9c0974ed773e008c37c6984d64bfc98ff1f085a1398566a191a9b94e003f59123557fb87fe01e27661093f23e64548cd5288
  | 32=>0xa58613fc939ddbefab83665892c65a7113a11a50df6721526bf7c30c3bab50014cb9bfd4a0c1f5cfd0c6b57748ba235f535169c1952db3707fd432f59b37cf4ced1aba7db07174068e33d504de75c1933431d658655b31d0f869a088534bc6835ee21ae4d8cf3afb32b81a44e73faa54ee8a08bfd72b80789af5a79da2de8f1f0c9c8a585eddf604110d7857c41616875112a2fd96916ae21b656770ad33f7eee6e3eca73b1700ed9ccd5b7aa13016e23cd00402bcd5009384b42e540f24dabfa392de9df44f7fce4c7c861b91946d8efc270eaf772becc61adee08d69448d08890e0fd7f3ff39aed65d1ade10de87fd328e3c13f4285f317520c4ded2c741ec7a5b3af42cac46ab6aa20148ecfa9c6e4b534fa9af42229ad7ad479fad4c342536307c175502c7b5da3e0450b0db0718ce3e1d02b2bf658511440109c43f09a230f4ec31c97b4a5561cc55b0c97db8c262f338e89a093c2d3818c80eae7403c959763d293ae8d191971c9b2d6d7a708e8130d7e83ad251959e5970eafdd83fd9b4c3093da0b4ff254109edcf3e6e35856dbfb9ed9a15f37d76c1cea8c2911734c8a64425658af8a0b7ccd50c4c75fbbbed38d90fbea08098bcc6ac180f798752cb062ee6a73ac010d0aa10ba540fd14889cfa22abb984304bd185c3f19e2ea889b50ab563a560d73d89c815ae946b3bbbf4c313b697fe418adf9693b9718ce77fb6b5ac35f5ab1865fcbf4daaaaac601e02e7a28bdd947bf495102cbf913fec42e46eb3c89b121019bc665f585e51ccc68302b328fb1881efa7cde7c9f57e137e1403c2c7e07eb3b0db3c5bcb40102a86984ec688e9103571004187bccac9bec5a59962606945cdd23c706cdf338746c525cc299070f768e07d8faa2caafa0e09e13edeb606016bc7eb3d8ff9a954806641326a70cc9e7a9d70734228129d360074b7932a1eca35babb78663cdb5b10a31c0db98044ae303ca9d9237b178002d4f03e28abc1e681438774f8f1c2358fdbcdade0a9bf67db56ec340808beaf0e777f11b8de780384569488b1481131e0450ff02ab4f7224c0a8ee5863a4dc15eeace56bd1a1dfb9190bd284ebffd7e6fe13a9bd67cd5074f29c2aa1e1222a0b72f7035ed48aa077511f6ce14ba91c877fe99cf1603cbd0209e98588fa46af4b0db0bc0bd64b9b47cba77a9ad83d598cc979ba76301f75e56f8a05ae65f0b670d4b73680ed67322bcfd4d90b1b72ab96d4357eaefb4258ee22c1fdcd9e42bf944a75538f0b6fa677740323947fc592448e9d7ce73faf783cce0123bc47540328f2d70dff8de0eeaa2998308d94a187d8985c5b95b70c6abc045619dac9666dc7ade47202d094a80efdb9417615bb1db5c501f76e2333ff61280455446ce4c4d7cdd4ad43c56af5ce45935854d89a20d3c8b647fed4f28d663d84141eb27e84db69
  | 33=>0xd5bf2227efeaf80f52cec7019f1ca375a2227e471270b9a35f43607ab34a9bfbcb7fd5195b65f823ce7e04342d241df11d85de4a24f0f81df3d0501a450b896ae04600576d88894c089aae1d69e42f36982f41a65f8b16689ddf41ea86d7f367e7a8c0297244fc05c7ef1dfd16ea796578baac9185f94ffb0deff1f2ae119e1c07a84b3474dbf6a4205d5a97682c477f4cf5d87cbac6f5a319b126dc49a9095dd60eba9944bcc2284714adf974bad4b576b8d33384b61094088324b608c6f68667862d44d93e0087cebbf32ceaf0b44d97e78effa2af51fde21520b450f6ac9c4cd892a8c9b28ebb61582046bab42f82e437d4d8077b466e1569da359303880afd94f3a2226dfa522307c9b74b0cfc22996efa73fe4eb057401f96a53d028460a4a2b574d767383f6320a5d04b7a6dde55e5beace7859c42080a069a02ef29e27d8987cf78d040aa48f14d7a49cc2d8dcb1c3994becf1986f62a38ddad2b54fdadf8a10230a477351cdd104e3a28cdb5da10121def71b37b6411b971eff4710527c1a1324c4a50b57c28a05b8e7b0193d6faace6ce0b06764c9ec904d95b395d1c5eee3e6a6c16425d03cf5149e0bfd4d10799fc0d92401fd002b6d26f6aeacae54281c1074f3bd10a1f3f91941206b7108fe63a3cb0e7d6b81cde45a9030654a4e50d744f57b3404c4afde67cbef5ab2cd8d3b68e37e13a0ad0fc98bdc84e4b145bc68288ede69c1c92e86b1fdeee9399ca5d9e4bab6e8664db4d2dbdc9102a683b2e54c4e61bcd35823a0426024bc1130294710f4c9c81faf2b42be949c3cfa9a95b413c854bdbb8f3aed3adff067bf1db4c6b7f5dda8f089e229d2975cf074035bddbc4e7643ddb0ad671f2a7084af241d479ef5a9044bb75bcb234553b820a94c837a24d6afc490ff601151eb6ca443f4b58fb9d16b8e34b4e5a4a01c5928bce1ea25ebd0e407841a54c97b97be4d3dc660b09a17ab31db75bb64fcfe466f1ee0b7e816c6658ad60d1002eead98c87ba96cace23a62709a25c3db64317efc5f2a882718eaa4df09ad1c1839c14b0a6afbf968e373495fe7a58c5c21144e5ac265e4b221465cfb836fd99abecdd6f28b3a5d3dc8016453ecb78ddb26b79aca70f00f2359c0f01f8fd89145ce103009b4dc2fa26214d15b6bf90dd0d9e0374eb268002affa018cdd5a56e857a756adafab1e4bb304bca49c0591d674461ab42e3704bcbbfc6a2b7c59d6b42dbbfc84d8be5aff1907dcfa95f99c87ce03944cca0d3ff620514e7da06327bd0d616497ef640aaab60f65bfd1d213dadf6b53ff8c6c7b62465e745e3d57d28f17c9e39d4e139e824f713643a7c3700a02f914f707043f2baf440e60286acd2a76ec06f7756f92e1ccd9425a0077b31ede220c5535a3fe3ea5c55b2d98d21a35ba9f992698a3209feea8e6a63d0043926580a26b
  | 34=>0x58b646a24d0bbeb932ba089f8471cb870f5ddca85a500a3045af47ca784ddc0985d832eae232bd3e88588f75453e436cb684512abf9dd5491bd111014503916280f06288dc06b0cecbbabc01a5b5b793c298b823ba47f0a30a48ad36814c8234e68177685fdfd95be00aaf790c91b2ef79997d137bbd2b120f62d77041a2de5fae21753758d379d6e9155a1d7a8e59b0fab1fd3755c0e8f9d6807c8e28369a34bb5d00c977236fb89c415c3102e44e2d425d6f014abcea2576459307e8e6668e10a8581d6b8a199c185c3d339d3bc200e33b855983bddb61f626f60002a40b7e3be6acc5dc4bc48bb4d3923c85f7bc5e3542225fa08a13ab62146cc488effef17efef309f182790569d4b6052ea830da76936294538ec9c243668d043acf3f18f9ac158782f6ed26f4caad980169682e9fe5560afeedb3e89e48d70d008a63c3182782f7c81ef695c5144953969099393eeec9cc6240b598bc4c1b884e5eeaf39637cde8536e3357083c49e726e5cafc1084a30fff85c122241a1c9d331cf0d3865896e4d7b8a76e5bd38f03d0294b7b5e51d28a6a3c644138941f322711100b93e2fd72b784d1010ea37e6960041a9f48bf9c10a74364b7549d6b1660b4eda25e073e597b5f354ab062ab0327d0dd8d030eda91ac1d50be7f01fb006956f4b4fc846fe7593b8b4888ed3698915dc6cac20db48ecc9ab0016565fd5b2cea306c701dc2d17e501fd058a9a750bb4cb352fdffeed696093b9e9cbcd060bc43842556725b074fbc729f5f7370ab9a4617cef52f5c1b107613b2fcaf995bf8869aa67c097539760e0208b28e931b1f353e74eb90aaf905094cdf7fcc765a834340d57a6be3e860b71bbcbecb23bc5bbe47e901c31b92f11df1983988c14183815a462ff0085b36f6db2023d61fed3e72ea3ca401d8a27f0c0f268c669ac200dc4dcee59f9d9560e8b746f2a35b9a08c9e0bc6d3a8449a71166d4026d964c62f4c1e833e036d8f558e47a33dc0a69dbf8ea5f7868059e7f40f763289a5345e599b5a272d4c2b2112a9a3340f8cc42cf7aab41484faef79bb55d1a2b29a9b0771a30ef0e21f1df64b29d5ef0422d65de48bfee8bdd87417efdbd5fc508cd474bb33cc7ff81ca216e08eeaed8fe64dcfe1ca4c2635cd44de59a81e7f6330f30c8160572e77813b8c1da589d96e87419e7b80f3ed0021f32f1e8f8e2bcb56b53b846c12fad163c6b3de702ab0b76365de29ec7a00705698cee462887ebb7aee66d2c000e6d9c0cd222119c6348611e5d559fcd77c691d8b26761191dd17fc3f1cc47b3c4ef3a46977183f7c6e71e5851e52412cbdf5be886a3012654ef3a60ef3ad2932bb4747386dd9e92acf3ddde4a786397add01ad706e750fed79f1bdcafcc571af33a73e8a30a85f5b4453605816e838d7cffd94a98d9b32c04a65445db275bbafc
  | 35=>0xcf912210748fcb8f220e7dcddc4d2e0c80cbd90b2e8a8449dac9364890c7eb473f069705ec4543449903ee8347c29fc1f6c14980a1c000038e59e3aad9a48eace29a895da2a9e38e69e29e3ae4ae19a6aacaa3a25b279e8969961ba9aa28a6928c6a9ec96b8ee8e6a219a9a228e88ad8aca288e2a268ad9e8b24a299eca22baaa68c219ad9ab8a2a65923929b21b6aa2bd258ad965a6ec258a5b2596fa6492e86aae8ae4be4ae7a26a29b27a28ae59e8ba88a096a7a6a279ac967a64b749b09ed9ee9ea8e6ba7aa2925aa696e96ab269ae92a89ea628ec8e6a1d865b2b863d279e5a6a868a62a26a27c649e17e3966c229a4ae59e7c20c2ab2a8e39abaa98eab669e69e59e5b2a9ac92796cc1c971a6893296b9ac966aad965aa49a6a219acaaa9e99abaa8a24c6bb329e696d7e5ae6969be3a299639a79a2ba6a2ec2f9a3aa7a67b2eae7aaa96bce9a6eb679e5a29a2bba8b2d9e7ba7a77a2c8e29e1ce78dfa25b229e69b1b28a258e396c9e5a65a698e9a2ba22a29969a2baa5a2ba2e9acaa8a609abaef92da2d9e0aa98a5b2396d96c8a6962a28ce99a8a228aaa679e19aeb69ae5af18649a09669e78669a692aa65a6995f9e2a6b9239de8e68a49ef9289a6c278e7a6ac70a2cb6bca79e49a1b29962a69a2c7e9aef8a0b2596b9e89a19e4aec8ad92da6a92b926a639eaa299a5962c22b2592b9ad8a9be7a698647a8ca99e8a658659ec82699f8edaa49aaa67aa4ae18a8a68a23a658ab96682d9689a892a96aa269298e3867aa79f0aacc28a659628eb92ace49a59668abaaaa2b91db21ae88a3a26a28ae7ba3aeaae29e58aca6d9ae9629a5a29ba6a249a896b9a492b9ec9e8ae4960a348e49a5c299e4ae9866a2596c9a696aaaa82ca239aa928969a2ca248b08e39a882ababc29aa5aa39aa9238e286ca2d9a8ae3a68b22ae6aad929a6b9209aac5f9eca619e6aa17e295f92392bb239a9a2b5606c10cdd75037ceed8c921c51756b41d75940594cd177f46ba41d4d48ac884171ec00c0aa1c697dc012c14f26f632a82eda0d6b1ba643a5f7ce5ed9433844d591760620ccd4cff2271ec593584f52a7442de9316de8a1060389a4b3bd1fec8d3bedc272e7ad8a7dd40b1c911e62083439fd2c3aee995e6b6bcaa4450db89ab86d840b35649f32ebea66a2d273f67137b327e36441eb5752faefd3643b9cb878715bd43644a5f40961f9df5ca031098bc5da3c13392203f582aed9fa3ff445ecd7eb1ea337836c6539754dc8f522b28b063ee1af871933011cbf7f92e9ae39100a79c593c5b3a3aa476e9cbafcd9b7993aba6f387bc32d9bae5cbfcc93b0651e069319e0615b4f2281dc7c696bf43f1cf1c407b6a59288283fdc1fb98e323cbc4419fafa45f1deca07c4f7785c11f0b1003d501fe4a860ab7c7858b9bb4eb2776cdccb5ed0cc6517a
  | 36=>0x286ca36315282c81620b8052028c11a05a02500f801a00e05701ec0ee078037016c0aa04801d0aa84d211a04a024811007403981e40c606902a00d84c2096040820c0182a5152899410c07c1b30a8c16c0a902300d86d811608a826811803623c8db00b80aa05602040f226205082b410407c03301a401000523c821400c00915611e88f005705302700ea0ae042016823a0aa03a80e80c200b050844807a0740328150084049019824812206302c91cc8e60aa028817000406802281d0014004238020407207905100000f02a02310a808200b00500ec86c405813111d055047602881106d036017811c46c24700080cc84c03a413001806401d01700f444c01e004810882204300d800845403f808801502201f01c800c01e02201a810005201c010804819e03600c803405401700a80100000260168044164016063809414008606082781140a4042820c0dc09102e81340080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002008010020040080100200400801002004008010020040080100200600c0180300600c020040080100280500a0180300600e01c04008010020040080120240480a0140280500b01602c0600c01a03c078100200400881102204409012024048090140280500a81702e05c0c0180300680d81e03c0780f82004809c138280500a01502b0600c81a03507e0fc200430901542c0640d41c83d88712a2b45d8c31aa3de3296281a1dc2134a0899fe49f36de8f5de11d33dc899bdc9b315a8959e31940589457e8973ad69215df9538548713d49321127751
  | _=>0
def pK7:Nat→Nat
  | 0=>0x28be93b17076c46ba82104fc48770eca5308373eb86d3ac4630a3c5d1b99946d7af44dd2b6876a8bc926030165484f79d47d024bb00a35a544d6e20f70940f4df383965e0c3afeb440254d58353a470f13cdb7520c2f236a1d709d2bbc461d0a64a1ccb9ca25908ca45d99621eddfdb45f89d7c55502a007dd90bbea5de858ecfa2bf6cf306d8e47bc8351d6d64ab45e7983bd780c80005b84b8296c654c3ef29c9d99ec130a7e40af35e00b4f44d6536a122651de14c2985a7c3306586a8becb12e20811bd494a69c697d59cc75d0b979161a9a116242cf6da5d0e7b713ababee9e08f5551066089e3c79fe30e32931337bb8060337a6791ca67de86a96c1b7b94bf034a54c2a8b291605f6c44fc1717a3dc9d39b085f5ba2b65053eed33691fc46b6cf0e65b1b73bd9b3507c192b2e55da751f076081f87978ab4bb2051de6bd7a8f95346d7ec3fd095065571cd4e07e56c3394b571155b0615319872163267c90a76f1008bbd59fe9a9060443178051c69d4a0201adc40538ba89e3a102c89cb0a3b8f83079ef51a11f9d9c79d6daf7d20ec586cd04d3a19c38caccecebe014033b0fe5fd1a654fbc795030a57ef3e30db988201638688d6b4c01cc9df952b73f1e9e8284b45b83818c50945d587c703f3a6afec965b85e0704f71f4e9564b62ade8383d42e3ac01ad8edb3e763e32089ec4efd9f26b47004044a27afbbcdaff3d747ebfc75c8c48f7f3f13ff68fc6c6abfe155af6dbc736e06e14df5e6cbda93ee034fa30b538358eb935e768bcc148d01dbc7c8e88a2be39992f1c600936161f82d5a225bb0a31af0f6df54f68312a410e35d73d74f220c195b0609dbe39fe6203dc7fbdd9c20d4b4bd1858ab5c412f2aad2fc6f30f97d29447211c8f3e4b3a1e758a85f8361a84367355e6236c4932fcfc371f732a974c493570c316f638c78bcfd983c4f720e35dc256a1c45d018f9baecf5b59aaf546f1dfc97d36264131040bb3bf83b2312992aa7bb6111d53c72b569dd121f4f68de6302eba8c49b1bec3e8bcc2d246435077aae71d6f1de3348244b39f84c9031ee598a07c7acbf81d3d9c454914ecc84eb9eedb478e305d1039c323863cf61b8cabbea00e29aeb83a09c195732616c014fe9ec73f73a37784032676cf32e17d51e556020b9776a9ee1ef7831ed95b8602a99f205718fe79a6b8a44cfdad3d1efd069643568bbc9839883f1c3782ee0dc45a967eec9f73953a6f19554d6acee8823887be822d123ae10991cdd9223a828eae3597825ce5601338939e7812b516352da7ca206093adad60a40748356a97697ecbe48e8453826a9cb5a32861ab93a82dfd2b0157aada397520c9b862f81ab75f901d9293a75cf575f416746c0bcf5fda41e58211c361f2948fa9c17a3cb5ad2de2d838b6e62b58de44f08a2c97a2c666da27097add
  | 1=>0x4fdb138c563522221175239c7e4f84ba177dfa30124301bf8accc8c7d009a0e94d36fa4abaa21b0d58ab4cc9bab121956bf7d0af010480daf6aa5d632766e8908902174a52e5ee36734fb70a08f26006a9a961b6eef08901902306df840778348476622c79db6b6fa7a71c3de520dab468d171de75bf39138e80b8ba792f8fa1359be6cfaa765b0b97b26c594975a817d854112970e85c54764ab4010d67187462f5e1d1a4016c51ad14ea2773d45104ed357261f82e231ffb4f395a731ea30e36782a710f9f4d0acf8b997495a951ed198f2d788abe83f024e33b17770330065c8945ab6cedae194f92fb5a80d82b709c4b19a014d3be918ba0e36fa0110469c1057aaa808549f3550e0f33825d8b18310ba235baa1beeb1baa6faae0a307d603e40f6baf175aece4e0bee6cab1fee5f9824797d867a2601447a6a4685fd6f53d5623f388564833adc1b5726457637a4718f1a46a06bc6a72ba89f797c1cdc9a3dfcb89eb8ea3a07d925ede23f8e606022a4391dd5fae679308c47680a205ba817d3584058c7383b4729e430af1637f2a2ff8ce986687bc0d2ed1d557fbda1e03dc0f3d506e6ce8c363d5118f56da2238cfa6561e107d879df7621ca43205020fbfdb859d5d2e6743d2942133647f21ac3edbbd2a7a8a957231b02ca1a93ff2f8ae6323578957ae0b635af9a7cb227629ab68381ba6f1613abd928b892507f1017d8c9061e14b4970287f03dcd65dd1020b9246624abe0f93ba8f7998f7332f1b8df2558464256ecd002f76957ef2814a2ec969f6550a0f6f95354b1d17e74e4dd42a0e46836261cd28399022a422eca794c19e794ee34066be35b662d2598a89eb0365e61856e7291ed4e27e7085933394cf03c603ec18333dee3cb7347558891a81b2c71ca300f3f334e5f5f69119bd4a56ca45b08be61c95c63700b7bb862169178aa3f50245a489a1301ea33294fe2359e0ef7e9032223c8ef99751e87f7073b3ac18a8300b93eec6bb33121acbd42a8770fad147ac3184a848a29aaa4cfcca3f4727ed2987f0a543ad78ae869b404f8bd62bf8ea8fc2b5f68beacce6f4ec02a6e5409993f7626c9b5a4840c77e56a14dba35ca2e3469998067279a776a0a0c8f09c411048712403bc3bd6001d157f02c489ec573d5d6ced900a8c928d849682c81284f0dda2921f73868ac94ea6400eae3ca7d646daef5bee799d75b4e3daa5b0204990cce0646446ed3c65b993b7f9f75eaa7685ced5649acf800fe12084c42e708a26994f6ac026919e2031079ec212ecf537c3f4bbd876f6356de57f784eda4a0ae9939099632f4704d9b178a005a25e4efdb4d25863e296ceca2a31572ae921e0571124e2cdce03160cecd7a3f5c0841584cd3122dbd693ad62d4168c83e5b3438d0091e888b25caf915d09376c57c21b5ae669a2c13576c792997
  | 2=>0x8d6aee71b681620eb1de20f6fd13f6ac48bd42af580bd7a62485b85f5b81de2df5bf82331df61d10f1cae589f1b81c7d95a9f8301407e8966cd396b0d27c31f6e7a017ff48989b7f31e40b970a6f854e714fe600956fbe5446486e85f06b000317fb9bd2eea399663594f1d35cdf06b7d44cea8e44e35b98030bd4d7f23f723b239c0a74cd8ae79cf638740a51b6b0031db72190678859834da4bcedfa2c1a79ebe585b78c89eaa1f299c1ee098b022d0b4dd010fb59936d8b93f8297ec9f71fe7b0c0fa7757b92278500072cb1ef216ce5f90a656e292100d0fc3f7ff3a596d607cfe2c4821bd265cd2f9fffb6a3fd51fba3b46442cdcd3d1818f7f697a07cbcad60286643b6d9e0e3a29c18e2af4d2fb0858cbba914e3faf61dab947565d67b5c8e2365d09600c82894fa94f1273524e90b137b1633dd5e7620f0ee8fb82f6473b75ebd748c5aebe3f29c6753dd7895702065ea1a8848a8a415296d14e6bc5114c111fd99df18d7fe441fcfe4cc143bfc530fb7e9505008c280a1c795cd8b21b8fbd645e76e026a7745e3f44278001a109085eb8e63844d0023369b72b660bfd67d74fcad55790a6f971c4b93276c2dc6e69a006a36052fa8174575a848cabc78f0a1eeab7978d5f9803f5a858b0ee2db58c24fbb70ff5701e3e640d08a67e0f0e0eab00cf4aa4267d5f6ccf7bd836d021ab33fd8aad741ea12a9ad3ee4293271e801f081c66ecd31cdeae4b83878edd369b418a927fe06af0cb6c014138dc502670d325ac202a418cbc947994792bb65e0d7a9a9bd1d1eeeb8cec70d1f31039d9a6954c9dfddd47debed2598f2920fdd2f33401dc78a3199be00daee21000802d6aad4c82f43f1fd31fdcf0d5a8162a009019fabad1583983edbda2e2d4b28ea938dbf04fe27bec3a9d2f161ace5326f8b5461a3be20e95dd0eaac6be799b9f9b9144ea671377010e9a8e0d09a89be91d98f32c853c24e10c347a8d4340878f04e080aad03aff963ab8eed0d3eef40c3b726ce5e56a713d75cee3d0fa10062fa3e83e766ecc9c4ed4696cf01c6c0497f9b9a883bdefa9bcebb8ca529aa8a6a13fc4bee8cc1483196df22a0c57933b0502487958a401573ef8a72e28d154c037fce188c151f95b2acbf7ec0396eed6642c6d50624d25b7eb522e59c242eed5f558cc4ca51da68a8042aab8d101aafd00c23745d89af32b055ecf61c87ebed69664e2ffd9a1930ce96fefc83bd7b9596806ef2608015e6731661e473ff919d0c9369eeb8bf7fd59c172c6889c0739ef973334c8766296a5ae4d360550c2cbef77635f101a0f89aadb5dfbcbad080792dad0decdc892548e97311d5cb9c4254b92ea273719fa9fec59a9de9f5d36db738823782521f7592f094fbac19084e0b883314eaa26353eb713eab3f0ea8bce842cb7b790a49536024cba8c0ef3671389
  | 3=>0x91493a882303f57a9a099e41c11c467c7c02746ef0b537bc7e38435ec975ca54864e1f04a05aae0b406aa5d7e7125fb5f68c0a98bb4a17d06615b7fec93d26b177dc9d26a9b2283afc7026fb115b56019c0a367f8d44eca231dce6187f6343c0656b4a21c27fd6df040432314cec98802f242a725c38b4046425ab052560f43b82072351d7eb02d8333512eaa594a75e187d8d7efee40c653d4256db561fbd3bbd00a2450f691d0bab442a9e1ad37c9a849c067ebd9ae4b5b2f01a464f886d8839dbf2d9cde7aec3306b6ba1385ccadc788a73a723cbc5b76da6c44a1494883d5b2ae4f89cbb893cb36247a6465719fed767bbf431d4ce77c7447e8938baa7d72163b96c46ca35da42ebc0f8a491c11cdc27d17ba39ead4c0d3b374df1778735d66c0930cd37edfc859bfdce0a895f0d3bc19e19ac4b8de5d093202d76d816cd54acd520b145cc75368258ea6cc55054b4adffe5c1b2b1983d294e42f100a96f3794ded49ac41a55c92b479c22046b3d5ae55feaa09def97040bbddca8de497b9b64fde0bf569afd2cf120bbd9d0ffaeac96b2a5afb369ea1c9a9a35595314933b9b3e2667755083a0136d98a087dab2de33396dbb26f3cb49f9466e264513a93192b5eab1f59c7660707bd01ba73421ce7ca752559b184edf0c9f31eec25c5af4d1a457be7eaf30e920c07315e2cce18398c6c27547ff3b25e6a8faf44e3423217a7dabcc06a16798cb2af8597785e7840975f86b73cfb11a31b8c4fd4722f2fbf6674094709bb51cb75ef01c33389bbbdb42c3e4e5896c27e225738f07eb27bf0f7c25c56dde58448f32b0bb4799d10016fd8515cfec600169494b534d96b65cceb40ba29b0c513d72cc09b9d8373aac800aecb9ab5f0bb5915ddf4cc0c59c8e2b489be3b668af24704d51a9db452b5de24b22a01c2d9b1fd04e4100f551c2379aca5dcd937ca3736a16b534a63c266f37672a1388c9b70229e79ccbdc4cf88d7eed40d4d97113fd59b6f6e6fe6b6b90137cfb0c5f921ed3f5f4be5665ba8b96ea5fb3ae5549701af93795be136f534352facc298543fa4ca453b91275aa2818723a048e630d9a4f8d74d54f64d12f674ba48a8cf7467d81e62701a103f02714a17d2bc62613852ceb19b841f2a694ea9f331f1d24c9a9d1fcd640ec7e115daf220c0ed153e8e66c449c0c95cc49162ae717078d10bec4ae02848783630296c9c989297d857a5f2f168d08fad6da994fe515043a421992812f58ff1b6372137c56786180665248870cf2285ac0f95c63a3b99b43f71cb53b8dba650df8feee17e15178c80838a126e33a351a533c2a0d700ea8b005360946f8b53140613d125f8ee415ea6e7412b0f3661201b96d8d96d65d2ef8d13882aebc65caab7c0dde2bab14cca134d9aa35e35ef404baa6130e9a05b7a6715020c068aaa97b761d0d
  | 4=>0x9a5e04032acc66b2361cfb394900f98ae560407af2af183ea806cd5a15c5e36eb908185747d4c75b9995372e036d1a299c17d0cb4a590585a407784a53b81f11232188e4509a08e3a952175f30d6525b98d8c71a3ed50822c213a6830b9a30f14096674e6294edf5a519727558e7c7648320fb8c2f99d300146b05419e06e7529f3da69862db0136f9536d50c00dbd3f7c50e1aa34305e79cb95013303ae002bbbba52affc0e89b2d5a0e41da260bbaa0cf1feb247b3040f6cc512d5b1093a3968a584b385171af540fb6d6aa34a07cabce7883f347adc89a9a4a5bf45def880d8fc8bc8b5a359b511876c4789b88aaac2d1585455aecfce249a8fe16c5c5c2e74e94fd942230b503b7103b1434cde36b3299a8900381a01b6127c8635252e67bd8d27dd2a1f01f190b6a6b13d5a69e9db7cff9e798ffd9ca80de5b7043721076bd8942eb1231696c2927c67927f29f7982fa767f85520654a26eef66a39f5f4117a3af8c6a5f65c5be2b366dba74cec838922763164e3f9225477f6cee722cd35b90b3c1316044172306910ae4b7e03e6f75ddbb383627793c5b0bc3a63d617315856df1a59e1b3a7e76e1a71058cad45b58709c0059c843eaec6a445613a7a98a74ed003ef1bc6f201c2d4289f76667516a4dc6a6ca7de34f839ea1d59346e378ce097f367e40685affaab1393105501ec6f3f171416d0c89a7ae4562372b0f2d8b60cfce6f3a992bcb6fd1205fab35e57d9a9d7b1220533ec63fe95a0a3b1cc97cfb6f2ce55d3d156b156ee02cce976f5c1d5dd6c7202d73c8cfd0a9f953e350df61ae257d0a19f1b0b3b18d16c67ff155cb99d6f03efe265905842c2f480a89b7aacd46363b76a961987c438db0e5caa98c0ad0166b5d1805a7ad72222973083dcca0c6e2c38036e836c2fce0a12021eaf4b4530f0e66e5a6a4e1d6a66ee8eb5597b5a812d4d678d67f4cc1e84d7b6dd0f1dfc25cf19b41540c6958bc16aa4061af96d6d472b22455bd59b210446019d5b87383fd634518961e5e30a2cf947a9c6ab7760a86a783a611019cb11126ebb62edfee3feff06f922860d1bdd9ebd6840347e1db2e4fb0c61200488abdd3162b2334e6f9550d745f5aef761d44fa34b20401acf9fabab2e2adc87c6ae3759b001a49fc06edfd96934f37d2fa6aeb975212dbe0adbaecb0c8bb1c2e227c899b14c5001256f8970189be8ee52eb03c59a12c046ec41e9494267b75f4dcd4fbcf863c79680409d3a2cfceda2effc65b31dcb42a4117bff1f6e7d18d33c9bae6ad08fd5cfad971aa05b1985007e2726935c733b4902e71ea1f990584088b8a07cbd479a0db62fb7a75a3a56ef42cdbcc72a571db8ee59ec0ab5f588f0350c58a06f6b775e92dbe9b0af5fd1587359582d2f3b3d646a0b6ca102573b6f9a01aa1c9b8a8977ac87735f0ae653967e67bd
  | 5=>0x39d1d1cd458adcf4be7b01a232e053f3496a51cfa55b84b86220c818ab7f35f4282d75d74e9ca7f67094ddfe07720d2b83081b251edc97a27f130bba79be8049463bbf253779d34a10ab431a07e360790a0a7bc8be41fb54ea102f8dc50459ce7554cb282ecebf4bd3c69eaed321dd06516a9a37cc315471846191fad3b5e74f8750adbd442df7284b222f0d3696d989378b879efbcc5cd8626e921234842cb871ab5c7ac99007d64002e2a4a509e855e51c945e500b1510aaedfe91a60338b6fb65b620a9524022b5f9cc8b5fbd08a13310113ec598d57934b7854f9fcaa0deb779b4054e34d2e833c425375ad806c209866eaa7d8bf30bc688fa3638f02fccc8032651be18ad1634be161013fd7d020e554ca703630c463322912ba35ed07e4dd59b2be72b81e87f398705fd65390419fed2ca870d12f4ba585f11e0dcd2bc287485700edafc0cd04eb53eed91f70b5d75765c1f8f9b075f5af08560d220c69d52d27cf341730d5b85800df5909ada051b5b3c12bd4657e9a70889b070344551bdcfd1da3974055a3322a24656703263a12f76b92aef706942a4b26cd975bfbf1b7173aa84b17651a2b5dee0517bc85ae69e25cd0e748af40cfdb9fd09b3347105cd4c0e39452a5697a5edd695b74cf0785860ce5b385f013807e9c086eaf5859e69a0aa3924b1ae68cc51058872ef5015778fca78fe7b30fb4e596cad86eb6ce1c25bab9901439a3dac170508003abb2f0a9077dea7aa03254714e6540e40aa28976e15740e644abb2ff93ed6a23f84ff3449f17d0d97bcd2383fa0a899b192db62915efdb907217467139e8a16eff84308bdaccb660288d13c340d52acf6a1044c7628585cbad0839a05002fe4d359b4a37092e53937f9d8a5ef23bf318911434e351f2d51b1dad1686e237299c4148e36047b024dfd7312aed32ab25526b0686d1ff19aaa3af45f52700bfdaa9bcb6f8407ab6b49d10239abba4a6e134a220808e808afaec29ec83df7871e5c9d02faaf01b8b150a120154b59986b0f44e30a1d816340d3c409edb100f434b94356ffdf61a10c752205ea9fbeed30b79cfe2692b4290c2156f993ec7e69e47010271ebc7178dfa2552a004594e39f066ebb6e0e70984cc282f54a656e7ea51342c316031522d7c74791fb96d9a599d6db35fc6ec8b1f860086bb4e0bc93e56abd47a8045ca889fcb5e414537ada60b12e9919f92829f0e6f568dea266860e6333017ec76d4703b1b45002c3a6d16b65b33fe2a3c5e9e5c4262de70274745faa06f9a16a06a1345c3b1cc9645223a95003efa62cef157538b7de3d2f33894a84378eaaddabe0303c7ff0710ba5b2a9036722fd8acbf03357723f48da0b3c8abf09ee1e90269617bedb6aa22795ebd61287a2c209f761b3f7140340765860c5f0a6105bdc9e015acd5afd2ec27baddafc09
  | 6=>0x5c81c89a61e8df65875a7a565c69a79a79e65961c75a85b65f81c71f71e8a29a079a86275969e7208605dc7e071e7a26d771e5a071f79d7197618dc6e076185b79d8db69e75b7dd85b81e7987226dd8db71d81e86371b7dd6616a17a271c79e95b71e5da7616e35e079cc59c0c94319bee9e6217569acfe9c1af6b3cc9b1429c737677278aedc75903c310d19971d1726b66ae4615f7849b2ab053c804a1541ea89c6d3eca70ea90b86d8f722027a424bde2d9e2fa1c6e2256ad746b93c2ece422fb4a9c2a93329501ed871020519532d033e2317ee16ff31fd10419c8d8d1444b5396d920fdf5c54183fbee68743085379697c361a710804b1c724697fa77da1cb128b76c27ba25c06faff621fe08ac0c5acdd0f8f669e4f9020b0d55538ad6d00aabc43346ef33a18b6e3a1394304f88ec695ad4c28785089b24c3fc493bbf867207ae3a04809f3e0bc6137a4e8d264a6bfdab8a4871659a6bf4e4d7bbdc394919a2da8d27c1e02342ec521723c5a15bfba4a0b689412d06df0798567d10e7c4ccacdbe3448e5a88c9726fda44d65bdff25b3daa099be9daab25c720dd687c5fce4894b7ea865a8629670907338cc1a96aab375fb108e29b4de5851de59acf4a59b729edc2b22ab8c1d78362f1fb1e6f586912035b07ccb5e0b2b1a4fe87d0237f7c8427afb2371e07ccba09906b7808d74a14502714672458cf2b97ad6b39ea9c3846484e01e833d4d67c6d790341bb3083a13317b85b9f9de2b6d65c971c5f046a76db69265a6d9bb3eb00526cd3d96d1181f12f1ec6541ea2c8464e03978ba30f854bea118237dfd06fa26c94829db70335ae02daae66f2beb55ec8efa713fa3f19bc7a32b2bb1a2f1ee6efd387c87a5f11030274f47e291476a0f82d62d1afbe5574439e923fe32358b7d9c8e4e7fa956114f5d10299c510a35099c15b55be31b84e14826ff17bcb762285052be30456f4a25d934e4d56c2ba07985613fa488c637cd54c846317c509aeacc38920c260a629027178994422868cdab8e07ca4945874506cc16cf71b8a2c7bddc19401e1cac7a349690c01fbb9891154ce6e84428cf03cc84a53955210d3ccd107ec2847c242fb7d661792f7210262ddbefd71dd08897e741ecfea1890e9c7c71fd66cd92673bb18635c59cdc5fc0c93d6fc77e0f0bb75d3f86f0eb707bfc141cbbe8c8b0357ee83eb506144901023c14825d0ecfc62fe3d7c1f8b28e35eb8c965d9e6fe68f4a6a0919919fe620702dbda03c71d54427d128c2fc1f5a3be6e640e3bc59218f2738aea02ed7b6a90305024f76eac53c99bb64a48cc5f6f8285d26984d274d637b4f2766cf9621b260479af93b5ba78ac2c99217bfbf0b87dd9c652ddd1659c0b106ec0cfe7ce909a62e78d2aa490f11700f456f2d8701871f9d918db249c88877111e58844052bc51d89c3
  | 7=>0x411e43660db02a90a982a50a862a10ab20a7829409a823407981da076019406a81660518164044010c04300da003000600911d036b0aa426509ac113044211e02a60a582b208a81e807501e8069015a0538152042810804080f400a11ec3680d8c3688a922a28a882a4898c262845a085815247191e02a40ab026882a8009000a00891c2476045405480d84780992116001400a09a226a04604710d9826382a207211f011001c008881141180132079044836011c226701704700ec2368044c05404404108a842600d400a001820400e9026104401b00d801e002c03900c803d010882620440cf028004300a80b2031c029000003f005c01c0118022010002f0014011002403300b8086007c01d0064021003c016000c00200480260034001021402d005408a029009e01b80c1020c0040094091017404d002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080200400801002004008010020040080100200600c0180300600c018040080100280500a0180300600c01803808010020040080100240500a0140300680d01a0380700e01e03c0801102a0540a81602e05c0b81702e0600c01903406c0d81b03607410020040084110230460981402a0560b4180310660d41d03a07a0f41e83f08a130268550d02c745382cb1250ba46d03572430c544e82c30f905840800051b8586dd71c75b79b71a8dc71b72186079c79865a6e071c71c71e7dc75d79d8a179b6d979a6647db75c6e065d8e17606dd65b72169a69e61a89e7
  | _=>0
def pK6:Nat→Nat
  | 0=>0x33c0500085009a010a61b0036003e007000944114822484450880099808000c04f0046008000ec016e20a000a02280430083007e00e4019802a204c009800e801b28220044048803a006400bc00b00c1007a009440880150032000802e80000044003c0170029001a0010010800100400801002004008010020040080100200400801002004010020040080100200400a0140280500a0140280500a0140280500a01c0380700e01c0580b01602c0680e01c0500a01602e06c0d81d03e0901b53d52005675978769a4a9a647757b5c59889976558742e851b411c0c96ae252b574ec0e0caaffa419f6b5d04e3129188d417e78a3d804a52fc21ca41a87acabc3b80b813c775df17b4e398b01fe5cc8032d705d87c54d02bf17405e8f2f71031e124a4b682e08051e529ec8839a2b595174e12db4301aa5bb5068c60b5943355c019e01107e59cc827c0c3f3498f8bd7d57ddf3f6d60301b1d17ecde531d467d9bca80588a030838224d3dcceb2a31deda4bdc98de654bb692ef10767445fea460e20f59a00e9fe417403211c97439777eab9f9275f3e510fc91f5b07489f610fb58887025609c92ed39a10c773665285108eda15298db76232f30903572d516ab23b0ea4c2b9e9eda19626a71ebc3b90068f6d3c3f59a4f08608128a8b2901835a45de62d4f22389778fad1447a1432a33e56c8101020f47d95e4cce160ef4d9a178e133045f96b8d73ba4cb37324b8659bd17e770bd18472cd42177e383ddae6049bbc723774e0813f7768a743dbd1623972c53b85a26998c9552748d4ddf60df9c2ab208b2d8
  | _=>0
def pRawFrame (k block:Nat):List Nat:=match k with
  | 11 =>
    let pos:=RO pK11 200 4 212 0 block
    (RC pK11 212 10 (min 16 (34-block*16)) (packedAt pK11 pos 24) (pos+24))
  | 10 =>
    let pos:=RO pK10 25688 6 26054 12 block
    (RC pK10 26102 67 (min 16 (961-block*16)) (packedAt pK10 pos 24) (pos+24))
  | 9 =>
    let pos:=RO pK9 295024 7 299224 16 block
    (RC pK9 299832 128 (min 16 (9599-block*16)) (packedAt pK9 pos 24) (pos+24))
  | 8 =>
    let pos:=RO pK8 289352 6 294470 16 block
    (RC pK8 295334 208 (min 16 (13634-block*16)) (packedAt pK8 pos 24) (pos+24))
  | 7 =>
    let pos:=RO pK7 56496 6 57816 13 block
    (RC pK7 57998 178 (min 16 (3514-block*16)) (packedAt pK7 pos 24) (pos+24))
  | 6 =>
    let pos:=RO pK6 2960 4 3104 9 block
    (RC pK6 3131 59 (min 16 (568-block*16)) (packedAt pK6 pos 24) (pos+24))
  | _=>[]
def pFrame (k:Nat):Nat→List Nat
  | 0=>pRawFrame k 0
  | n+1=>pRawFrame k (Nat.succ n)
def SO (k i:Nat):Nat:=(pFrame k (i/16)).getD (i%16) 0
def Sz (k i:Nat):List (Nat×Nat):=match k with
  | 11=>(selectLive (SO k i) (List.range 10)).map fun j =>
    let code:=packedAt pK11 (322+j*7) 7
    (code %512,code/512)
  | 10=>(selectLive (SO k i) (List.range 67)).map fun j =>
    let code:=packedAt pK10 (26839+j*11) 11
    (code %512,code/512)
  | 9=>(selectLive (SO k i) (List.range 128)).map fun j =>
    let code:=packedAt pK9 (301240+j*12) 12
    (code %512,code/512)
  | 8=>(selectLive (SO k i) (List.range 208)).map fun j =>
    let code:=packedAt pK8 (297622+j*13) 13
    (code %512,code/512)
  | 7=>(selectLive (SO k i) (List.range 178)).map fun j =>
    let code:=packedAt pK7 (59956+j*14) 14
    (code %512,code/512)
  | 6=>(selectLive (SO k i) (List.range 59)).map fun j =>
    let code:=packedAt pK6 (3780+j*15) 15
    (code %512,code/512)
  | _=>[]
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
def Si:List Nat:=[410,411,412,413,414,415,416,417,418,419,420,421,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199]
def RT:List Move:=[swapRows 48,swapRows 33]
def Sw (g:Atlas) (k i:Nat) (c:Nat×Nat):Option BoundPool :=
  let j:=min (Si.getD c.1 0) 421
  materialize true (roots g) (selectLive c.2 (ToolchainStatic.Qj g k i)) (QL j) (Q0 j)
def RU (g:Atlas) (k i:Nat):List BoundPool :=
  (Sz k i).filterMap (Sw g k i)
theorem Sq
    (cf:∀ j:Fin 422,Lower true (Q1 j.val) (Q2 j.val) (Q0 j.val)) :
    Qk RT RU Ql (asRow Sx) (asRow Sv):=by
  refine ⟨?_,raw_faithful _ _ _,?_,?_⟩
  · unfold properPairs; decide +kernel
  · decide +kernel
  · intro k i hi p hp
    obtain ⟨c,hc,hbuild⟩:=List.mem_filterMap.mp hp
    apply materialize_sound ?_ hbuild
    have hr:roots Ql=QH:=by decide +kernel
    have ht:target Ql=QA:=rfl
    rw [hr,ht]
    exact RS (min (Si.getD c.1 0) 421) (by omega)
      (cf ⟨min (Si.getD c.1 0) 421,by omega⟩)
theorem Sc
    (cf:∀ j:Fin 422,Lower true (Q1 j.val) (Q2 j.val) (Q0 j.val))
    (cert:QP RT RU Ql):Lower true QH QA 13:=by
  exact Rv (Sq cf) cert (by decide +kernel) (by decide)
    [(inputs.getD 0 zero,6,7),(inputs.getD 1 zero,5,7),(inputs.getD 2 zero,3,7),(inputs.getD 3 zero,6,14),(inputs.getD 4 zero,5,21),(inputs.getD 5 zero,6,38)] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model
noncomputable def QB (k i:Nat):Bool :=
  if i<count Ql k then Q8 RT RU Ql k i else true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Sd (b:Fin 2):segment (QB 5) (b.val*16) 16=true:=by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Se (b:Fin 36):segment (QB 6) (b.val*16) 16=true:=by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Sf (b:Fin 220):segment (QB 7) (b.val*16) 16=true:=by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Sg (b:Fin 853):segment (QB 8) (b.val*16) 16=true:=by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Sh (b:Fin 600):segment (QB 9) (b.val*16) 16=true:=by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem SJ (b:Fin 61):segment (QB 10) (b.val*16) 16=true:=by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem SK (b:Fin 3):segment (QB 11) (b.val*16) 16=true:=by
  fin_cases b <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem SL (b:Fin 1):segment (QB 12) (b.val*16) 16=true:=by
  fin_cases b <;> decide +kernel
theorem T1:QP RT RU Ql:=by
  intro k hk i hi
  change k ≤ 12 at hk
  interval_cases k
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · exact False.elim (Nat.not_lt_zero i hi)
  · have hI:i<26:=hi
    have h:=segmentRange (start:=i/16*16) (Sd ⟨i/16,by omega⟩) i (by omega) (by omega)
    simpa only [QB,if_pos hi] using h
  · have hI:i<568:=hi
    have h:=segmentRange (start:=i/16*16) (Se ⟨i/16,by omega⟩) i (by omega) (by omega)
    simpa only [QB,if_pos hi] using h
  · have hI:i<3514:=hi
    have h:=segmentRange (start:=i/16*16) (Sf ⟨i/16,by omega⟩) i (by omega) (by omega)
    simpa only [QB,if_pos hi] using h
  · have hI:i<13634:=hi
    have h:=segmentRange (start:=i/16*16) (Sg ⟨i/16,by omega⟩) i (by omega) (by omega)
    simpa only [QB,if_pos hi] using h
  · have hI:i<9599:=hi
    have h:=segmentRange (start:=i/16*16) (Sh ⟨i/16,by omega⟩) i (by omega) (by omega)
    simpa only [QB,if_pos hi] using h
  · have hI:i<961:=hi
    have h:=segmentRange (start:=i/16*16) (SJ ⟨i/16,by omega⟩) i (by omega) (by omega)
    simpa only [QB,if_pos hi] using h
  · have hI:i<34:=hi
    have h:=segmentRange (start:=i/16*16) (SK ⟨i/16,by omega⟩) i (by omega) (by omega)
    simpa only [QB,if_pos hi] using h
  · have hI:i<1:=hi
    have h:=segmentRange (start:=i/16*16) (SL ⟨i/16,by omega⟩) i (by omega) (by omega)
    simpa only [QB,if_pos hi] using h
end PEqualNP.Outside.L_meta_48825
namespace PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Q9:List Sig:=QH
def Qi:Sig:=QA
def S6 (x:Fin 6→Bool):Bool:=Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i:Fin 6,if x i then 2 ^ (i:ℕ) else 0)
def S2 (r:Row) (i:Fin 6):=bit r (Q9.getD i.val zero)
theorem T0:∀ r,S6 (S2 r)=bit r Qi:=by decide +kernel
theorem raw6:List.ofFn (fun i:Fin 6=>Q9.getD i.val zero)=Q9:=by decide +kernel
theorem T2 (gs:List Gate) (o:Nat) (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (h:∀ x,Circuit.eval ⟨gs,o⟩ (List.ofFn x)=S6 x):(execute gs Q9).getD o zero=Qi:=by
  apply bit_ext
  intro r
  have e:List.ofFn (S2 r)=Q9.map (bit r):=by rw [←raw6,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r Q9 (fun g hg=>(legal g hg).1),←e]
  exact (h (S2 r)).trans (T0 r)
theorem Rx (low:Lower true Q9 Qi 13)
    (gs:List Gate) (o:Nat) (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (h:∀ x,Circuit.eval ⟨gs,o⟩ (List.ofFn x)=S6 x):13 ≤ gs.countP (fun g=>!isNot g):=by
  have pg:proper Qi:=proper_of _ (by decide +kernel)
  have out:=getRep (u:=true) (execute gs Q9) o
  rw [T2 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_48825.Model.Repr at out
  rw [nrm_id (by decide +kernel:bit 0 Qi=false)] at out
  obtain ⟨k,S,hk,run,sub⟩:=extractPlan gs Q9 legal (by simp) pg (out.resolve_right (fun h=>h pg))
  rw [nrm_map (by decide +kernel:Q9.all plainWord=true)] at sub
  have rr:=list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplied:supply true (Q9.map observe) (S.toList.map observe):=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q,B,hr,hit,hq⟩:=contraction (observe_proper pg) rr _ Reach.start supplied
  have bound:=low q B hr hit
  omega
def mono:List Gate:=[⟨.and,[1,4]⟩,⟨.or,[1,4]⟩,⟨.or,[2,4]⟩,⟨.or,[0,6]⟩,⟨.and,[2,7]⟩,⟨.and,[1,8]⟩,⟨.or,[0,10]⟩,⟨.and,[9,10]⟩,⟨.and,[3,11]⟩,⟨.or,[3,11]⟩,⟨.or,[13,14]⟩,⟨.and,[12,15]⟩,⟨.and,[5,17]⟩,⟨.or,[16,18]⟩]
theorem Sj:∀ g ∈ mono,g.op ∈ ({GateOp.and,GateOp.or}:Set GateOp) ∧ g.inputs.length ≤ 2:=by
  intro g hg
  simp only [mono,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem Sn:∀ x,Circuit.eval ⟨mono,19⟩ (List.ofFn x)=S6 x:=by decide +kernel
theorem T3 (low:Lower true Q9 Qi 13):∀ s:ℕ,PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x:Fin 6→Bool=>Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i:Fin 6,if x i then 2 ^ (i:ℕ) else 0)) s→∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x:Fin 6→Bool,C.eval (List.ofFn x)=Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i:Fin 6,if x i then 2 ^ (i:ℕ) else 0):=by
  intro s hs
  obtain ⟨⟨gs,o⟩,legal,hsize,correct⟩:=hs
  by_cases clean:∀ g ∈ gs,g.op ≠ GateOp.not
  · refine ⟨⟨gs,o⟩,?_,hsize,correct⟩
    intro g hg
    obtain ⟨op,len⟩:=legal g hg
    refine ⟨?_,len⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
    exact op.elim Or.inl (fun h=>Or.inr (h.resolve_right (clean g hg)))
  · push Not at clean
    obtain ⟨a,ha,hop⟩:=clean
    have lo:=Rx low gs o legal (fun x=>correct x)
    have less:gs.countP (fun g=>!isNot g) < gs.length:=by
      by_contra! bad
      have e:=List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot,hop] at e
    refine ⟨⟨mono,19⟩,Sj,?_,fun x=>Sn x⟩
    change mono.length ≤ s
    have hm:mono.length=14:=rfl
    change gs.length ≤ s at hsize
    omega
end PEqualNP.Outside.L_meta_48825
open PEqualNP.Outside.L_meta_48825 in
theorem PEqualNP.Outside.L_meta_48825:∀ s:ℕ,PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x:Fin 6→Bool=>Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i:Fin 6,if x i then 2 ^ (i:ℕ) else 0)) s→∃ C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x:Fin 6→Bool,C.eval (List.ofFn x)=Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i:Fin 6,if x i then 2 ^ (i:ℕ) else 0) :=
  T3 (Sc SI T1)
