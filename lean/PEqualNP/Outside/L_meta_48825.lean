import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import Mathlib.Data.Fin.VecNotation

-- The live-wire search, checker and input-fixing lift are copied from merged L_meta_40411,
-- which copies L_meta_10856 in this Apache-2.0 repository and follows L_meta_8453 and L_meta_1667.
-- New here are this function's tables, symmetry and encoding helpers, lift and AND/OR circuit.
-- Static-pool compression adapts the shared helper-1 codec for this search.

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
open Model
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


def historyChoices : Nat → Nat → List Sig → List Choice
  | 0, _, _ => []
  | n+1, bits, bank =>
    let a := bank.getD (bits &&& 15) zero
    let b := bank.getD ((bits >>> 4) &&& 15) zero
    let c : Choice := ((bits >>> 8) &&& 3,a,b)
    c :: historyChoices n (bits >>> 10) (bank ++ [choiceVal c])

abbrev PoolSpec := Nat × Nat

def unpackPoolSpecs (depth : Nat) : Nat → Nat → List PoolSpec
  | 0, _ => []
  | n+1, bits =>
    (bits % 512,(bits >>> 9) &&& ((1 <<< depth)-1)) ::
      unpackPoolSpecs depth n (bits >>> (9+depth))

def infoPoolSpecs (depth info : Nat) : List PoolSpec :=
  if info % 2 == 1 then [] else unpackPoolSpecs depth ((info >>> 1) % 256) (info >>> 9)

def infoTerminal (info : Nat) : Bool := info % 2 == 1
def infoCut (info : Nat) : Nat := (info >>> 1) % 512
def infoPaymask (info : Nat) : Nat := info >>> 10

def rowPools (raw : List Sig) (depth bits : Nat)
    (cutDomain : Nat → Sig) (cutBound : Nat → Nat) (specs : List PoolSpec) : List BoundPool :=
  specs.filterMap fun spec =>
    materialize true raw (selectLive spec.2 (historyChoices depth bits raw))
      (cutDomain spec.1) (cutBound spec.1)

theorem rowPools_valid {raw : List Sig} {T : Sig} {depth bits : Nat}
    {cutDomain : Nat → Sig} {cutBound : Nat → Nat} {specs : List PoolSpec}
    (slices : ∀ spec ∈ specs, Slice true raw T (cutDomain spec.1) (cutBound spec.1)) :
    ∀ pool ∈ rowPools raw depth bits cutDomain cutBound specs, ValidPool true raw T pool := by
  intro pool hp
  obtain ⟨spec, hs, hm⟩ := List.mem_filterMap.mp hp
  exact materialize_sound (slices spec hs) hm

def terminalTest (raw ws : List Sig) (depth bits info k : Nat)
    (cutDomain : Nat → Sig) (cutBound : Nat → Nat) : Bool :=
  let cs := selectLive (infoPaymask info) (historyChoices depth bits raw)
  let d := cutDomain (infoCut info)
  let lb := cutBound (infoCut info)
  (makePool true d raw cs).any (fun pool => poolCut true d lb k cs.length pool ws)

theorem terminalTest_sound {raw ws : List Sig} {T : Sig} {depth bits info k : Nat}
    {cutDomain : Nat → Sig} {cutBound : Nat → Nat}
    (slice : Slice true raw T (cutDomain (infoCut info)) (cutBound (infoCut info)))
    (nd : ws.Nodup)
    (test : terminalTest raw ws depth bits info k cutDomain cutBound = true) :
    Impossible true T k ws.toFinset := by
  simp only [terminalTest,Option.any_eq_true] at test
  obtain ⟨pool, build, cut⟩ := test
  exact poolCut_sound slice _ build nd cut


noncomputable def poolCheckRow (cutDomain : Nat → Sig)
    (cutBound : Nat → Nat) (g : Atlas) (k i : Nat) : Bool :=
  let ws := items g k i
  let vs := ws.map Prod.fst
  let info := tip g k i
  let depth := top g-k
  let bits := record g k i
  decide vs.Nodup && !vs.contains (target g) &&
    (if infoTerminal info then
      terminalTest (roots g) vs depth bits info k cutDomain cutBound
    else
      testAll (k,ws.length,ws,preCov true ws,
        rowPools (roots g) depth bits cutDomain cutBound (infoPoolSpecs depth info),
        links g (k-1)) ws)

def PoolReady (cutDomain : Nat → Sig) (cutBound : Nat → Nat)
    (g : Atlas) (r s : Fin 152 → Row) : Prop :=
  properPairs (target g) r s ∧ (∀ a ∈ first g, faithful r s a) ∧
    ∀ k i, i < count g k →
      (infoTerminal (tip g k i) = true →
        Slice true (roots g) (target g) (cutDomain (infoCut (tip g k i)))
          (cutBound (infoCut (tip g k i)))) ∧
      (∀ spec ∈ infoPoolSpecs (top g-k) (tip g k i),
        Slice true (roots g) (target g) (cutDomain spec.1) (cutBound spec.1))

theorem poolChecked {cutDomain : Nat → Sig} {cutBound : Nat → Nat}
    {g : Atlas} {r s} (ready : PoolReady cutDomain cutBound g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, poolCheckRow cutDomain cutBound g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h := good k (by omega) i hi
    simp only [poolCheckRow,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    cases ht : infoTerminal (tip g k i) with
    | false =>
      simp only [ht,Bool.false_eq_true,ite_false] at h
      by_cases hk : k=0
      · subst k
        intro n cap run
        have : n=0 := by omega
        subst n
        have hm : target g ∈ (vals g 0 i).toFinset := run.1 ▸ Finset.mem_singleton_self _
        exact h.1.2 (List.mem_toFinset.mp hm)
      apply node_sound (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
      · intro a ha
        exact decode_faithful _ _ _ _ _ ready.2.1 _ ((selectLive_sub _ _).subset ha)
      · exact rowPools_valid (ready.2.2 k i hi).2
      · intro tag xs hx
        simp only [links] at hx
        split at hx
        next le =>
          obtain rfl := List.mem_singleton.mp hx
          exact variant_ok (ih (k-1) (by omega) (fun l hl => good l (by omega)) _ le) _
        next => simp at hx
    | true =>
      simp only [ht,ite_true] at h
      exact terminalTest_sound ((ready.2.2 k i hi).1 ht) h.1.1 h.2


def PoolComplete (cutDomain : Nat → Sig) (cutBound : Nat → Nat) (g : Atlas) :=
  ∀ k ≤ top g, ∀ i < count g k, poolCheckRow cutDomain cutBound g k i = true

theorem poolFrozen {cutDomain : Nat → Sig} {cutBound : Nat → Nat} {g : Atlas} {p n}
    (ready : PoolReady cutDomain cutBound g p n)
    (complete : PoolComplete cutDomain cutBound g)
    (atRoot : vals g (top g) 0 = roots g) (row : 0 < count g (top g))
    (xs : List (Sig × Row × Row)) (pr : proper (target g))
    (test : checkEssential (target g) (roots g) xs = true)
    (names : xs.map Prod.fst = roots g) :
    Lower true (roots g) (target g) (top g+1) := by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [← atRoot]
    exact poolChecked ready _ complete 0 row

def PoolInterval (cutDomain : Nat → Sig) (cutBound : Nat → Nat)
    (g : Atlas) (k start size : Nat) :=
  ∀ i, start ≤ i → i < start+size → poolCheckRow cutDomain cutBound g k i = true

theorem poolBlock {cutDomain : Nat → Sig} {cutBound : Nat → Nat}
    {g : Atlas} {k start size : Nat}
    (checked : ∀ i : Fin size,
      poolCheckRow cutDomain cutBound g k (start+i.val) = true) :
    PoolInterval cutDomain cutBound g k start size := by
  intro i lo hi
  have h := checked ⟨i-start, by omega⟩
  have eq : start+(i-start)=i := by omega
  simpa only [eq] using h

theorem poolConcat {cutDomain : Nat → Sig} {cutBound : Nat → Nat}
    {g : Atlas} {k start size tail : Nat}
    (left : PoolInterval cutDomain cutBound g k start size)
    (right : PoolInterval cutDomain cutBound g k (start+size) tail) :
    PoolInterval cutDomain cutBound g k start (size+tail) := by
  intro i lo hi
  by_cases h : i < start+size
  · exact left i lo h
  · exact right i (by omega) (by omega)

def PoolBlocks (cutDomain : Nat → Sig) (cutBound : Nat → Nat)
    (g : Atlas) (k blocks width : Nat) :=
  ∀ block : Fin blocks, ∀ offset : Fin width,
    block.val*width+offset.val < count g k →
    poolCheckRow cutDomain cutBound g k (block.val*width+offset.val) = true

theorem poolCovered {cutDomain : Nat → Sig} {cutBound : Nat → Nat}
    {g : Atlas} {k blocks width : Nat} (positive : 0 < width)
    (size : count g k ≤ blocks*width)
    (checked : PoolBlocks cutDomain cutBound g k blocks width) :
    ∀ i < count g k, poolCheckRow cutDomain cutBound g k i = true := by
  intro i hi
  have bound : i/width < blocks := by
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    omega
  have h := checked ⟨i/width,bound⟩ ⟨i%width,Nat.mod_lt i positive⟩
  have eq : i/width*width+i%width=i := by simpa only [Nat.mul_comm] using Nat.div_add_mod i width
  have result : i < count g k → poolCheckRow cutDomain cutBound g k i = true := by
    simpa only [eq] using h
  exact result hi


private theorem generalBitOne (i : Row) : bit i one = true := by
  unfold bit one
  rw [BitVec.getLsbD_allOnes]
  simp

theorem zeroSlice {raw : List Sig} {T : Sig} (pro : proper T) :
    Slice true raw T one 0 := by
  refine ⟨id, raw, generalBitOne, ?_, ?_, ?_⟩
  · intro a ha
    exact Or.inl (List.mem_map_of_mem ha)
  · exact observe_proper pro
  · intro p bank reach present
    exact Nat.zero_le p

noncomputable def generalMapCheck (ms : List Move) (raw : List Sig) (T : Sig)
    (base : List Sig) (G : Sig) : Bool :=
  eqF (movedWord ms T) G && raw.all (fun a => availF true one base (movedWord ms a))

theorem generalSlice {ms : List Move} {raw base : List Sig} {T G d : Sig} {L : Nat}
    (ok : generalMapCheck ms raw T base G = true)
    (all : movedWord ms d = one) (pro : proper G) (low : Lower true base G L) :
    Slice true raw T d L := by
  simp only [generalMapCheck, Bool.and_eq_true, eqF_eq, beq_iff_eq,
    List.all_eq_true, availF_eq] at ok
  have obs : restrictRows (movedRow ms) (observe T) = observe G := by
    rw [← observe_rename, ← moved_eq_rename, ok.1]
  refine ⟨movedRow ms, base, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [← bit_moved, all, generalBitOne]
  · intro a ha
    rw [← observe_rename, ← moved_eq_rename]
    have h := availableB_sound (u := true) (f := id) (d := one)
      (bank := base.map observe) (pool := base) (a := movedWord ms a)
      (fun r => generalBitOne r) (fun v hv => Or.inl (List.mem_map_of_mem hv)) (ok.2 a ha)
    exact h
  · rw [obs]
    exact observe_proper pro
  · rw [obs]
    exact low
def cfInfo : Nat → Nat
  | 0 => 0xa6f84135f082cbe10497c208cf84171f082e7821ecf04399e005d3c10ea7821e4f00289e087e3c10ec780168f001e1e087aba1165740272e845a5d0098ba01217422f8e845b1d08ba3a00787422d0e8458db093cb612696c0462d849e9b09353600726c24f0d849c1b0931ae14755c28cab810c570a3b2e14665c28e4b8518970a3a2e00633c30ca7861a4f0c371e18663c30d47801b0f0c321e186cf22349e446e3c88d4790130f22341e446f1c88d63900b4722348e446e1c88d43911b0722365d44a8ba805c7512a8ea2561d408e9a89553500b26a0144d44ae1a89543512a6da2965b4528b68a526d14b0da296cb45299680592d00a25a2968b4529168a535d18a2ba0159746292e84145d18ae3a314c7402a8e80511d18ac3a0153cc4cc798990f30138e62651cc04c39811cb31329662662cc04859899c331325d62a63ac5487580926b1530d62a41ac54d558a92ab1531560242ac54d158a92db1929b632436c04b2d8c925b0828b6024a6c04a4d80909b192c3632639c588738b19671622ce08619c088d38b18a716214e2c649c58a6b8d10d71a22ae34515c6882b8d11971a292e04545c689678e10cf1c269e38453c1092784118f1c251e084c3c70f1c10f63821f47043c8e04661c20f43821f0702340e087e9a11753410f26845c4d08b61a21743412b06824ecb09399612792c24c25889e8b0939160a582c24ee3851cc70a3a8e08711c28ec3851c87061a0e147cb22369642662c88d85911ac3243686422e0c849d5512b2aa1531544ac2a895d1512b22a2570544ac0a89594d14b49a2961345298692590d0c341a11634c4ca299198530b092646624c28e098498cb1534962a612c54d458a988b1534162a602c54c638b194716308e2c461c98c438519070c3c7123a8e24761c48e83888cc3143a8624760c44681891c2694590d28b41a496514a2d22925b0522340a496b2c94d25929a8b253416446b0c94d21911a832234064a6cb293516514b0ca4d41949ac9293512526b04a4d40949a8aa9544554aa0aa345454aa88a95541512a69a5945345292696504d2ca61a594434b29068a58e32721c64e618c9c8318a98a32701468e608c9ca699590d32b28a656414c68a498990932b2826564b2cb486596924b2d20962a4a2c5484596920b2d018e9c451cb88238d11872e210e2c441cb861839e43043f06067c0c0cf5142ae22855d050ab80a15730c2cf21839c830b3c060e74922b612456d048adc0909aa8a1d61146ac828b5c050a91862e610c5ce41879c030f34512ba0a2575044aec08895a491da0926b4824b6c048a99451ea08a6d4414bac028958c31f20865e420cbcc018a9430abc061579042af00855e228add0513b8822b74044ee124aec0495d8412bb4024f68a29f40455e820add40149a061af90433f0106be400cfc
  | 1 => 0x10410f90426f10446e1049ec1053e81063e01043e0107bc0111b8011bb00137a0018fa37c00eaf801e5f00373e00767c00f4f801a9f003e3e00747c00cdf402cbe80517d00acfa0171f402b9e805b3d00a67a0174f402a9e80593d00bc7a0158f40297d8094fb0131f60243ec04b3d809c7b0128f6026aec0495d809cbb0129760262ec04f1d8094f70231ee0465dc08e3b81187702236e0472dc08a5b811d370225de0863bc109b782196f0422de0846bc10d578212af04365e084b7c2
  | _ => 0
def cfMask (j : Nat) := packedAt cfInfo (23*j) 6
def cfBound (j : Nat) := packedAt cfInfo (23*j+6) 4
def cfFixed (j : Nat) := packedAt cfInfo (23*j+10) 6
def cfOnes (j : Nat) := packedAt cfInfo (23*j+16) 6
def cfGlobalTarget : Sig := 0xfee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080
def cfWord (j : Nat) : Sig := movedWord (fixRows (cfFixed j ^^^ cfOnes j) (cfOnes j)) cfGlobalTarget
def cfCount (j : Nat) := packedAt cfInfo (23*j+22) 1 == 1
def cfRoots (j : Nat) : List Sig := (selected (cfMask j)).map Prod.snd
def cfDomain (j : Nat) : Sig :=
  ((selected (cfFixed j)).map fun (v,w) => if (cfOnes j).testBit v then w else neg w).foldl (· &&& ·) one
def cfFix (j : Nat) : List Move := fixRows (63 ^^^ (cfMask j ||| cfOnes j)) (cfOnes j)
def cfWitnesses (j : Nat) : List (Sig × Row × Row) :=
  let target := (cfWord j).toNat
  (selected (cfMask j)).map fun (v,w) =>
    let delta := 2^v
    let r := ((List.range 64).find? fun r =>
      !r.testBit v && (target.testBit r != target.testBit (r+delta))).getD 0
    (w,Fin.ofNat 512 r,Fin.ofNat 512 (r+delta))
def cfCountCheck (j : Nat) : Bool :=
  if cfCount j then properB (cfWord j) && checkEssential (cfWord j) (cfRoots j) (cfWitnesses j) &&
    decide (((cfWitnesses j).map Prod.fst).toFinset.card-1=cfBound j)
  else true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfCountChecks : (List.range 422).all cfCountCheck = true := by decide +kernel

theorem cfCountBound (j : Nat) (hj : j<422) (hc : cfCount j = true) :
    Lower true (cfRoots j) (cfWord j) (cfBound j) := by
  have h := List.all_eq_true.mp cfCountChecks j (List.mem_range.mpr hj)
  simp only [cfCountCheck,hc,ite_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have low := lower_count (u:=true) (proper_of _ h.1.1) (cfWitnesses j) h.1.2
  rw [h.2] at low
  exact low

theorem cfSlice {raw T} (j : Nat)
    (ok : checkMap (cfFix j) raw T (cfRoots j) (cfWord j) = true)
    (domain : movedWord (cfFix j) (cfDomain j) = one)
    (pr : properB (cfWord j) = true)
    (low : Lower true (cfRoots j) (cfWord j) (cfBound j)) :
    Slice true raw T (cfDomain j) (cfBound j) :=
  slice_correct ok domain (proper_of _ pr) low

def cfGlobalRoots : List Sig := (selected 63).map Prod.snd
def cfGlobalCheck (j : Nat) : Bool :=
  properB (cfWord j) && (movedWord (cfFix j) (cfDomain j) == one) &&
    checkMap (cfFix j) cfGlobalRoots cfGlobalTarget (cfRoots j) (cfWord j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfGlobalChecks : (List.range 422).all cfGlobalCheck = true := by decide +kernel

theorem cfGlobalSlice (j : Nat) (hj : j<422)
    (low : Lower true (cfRoots j) (cfWord j) (cfBound j)) :
    Slice true cfGlobalRoots cfGlobalTarget (cfDomain j) (cfBound j) := by
  have h := List.all_eq_true.mp cfGlobalChecks j (List.mem_range.mpr hj)
  simp only [cfGlobalCheck,Bool.and_eq_true,beq_iff_eq] at h
  exact cfSlice j h.2 h.1.2 h.1.1 low
def cfLiftData : Nat := 0x77a50f6780d9c0ae6cee373d0d8f2355a8d13033618c5242f5a8b9282d310a50a275a89928232888924214c0750a19208590a153c84cf4123b844a2103103cfc0d3d02cf20a3b82482062080ca201

def cfLiftParent (i : Nat) := (cfLiftData >>> (18*i)) % 512
def cfLiftChild (i : Nat) := (cfLiftData >>> (18*i+9)) % 512
def cfLost (j c : Nat) : List (Sig × Row × Row) :=
  (cfWitnesses j).filter fun x => !(cfRoots c).contains x.1
def cfLiftCheck (i : Nat) : Bool :=
  let j := cfLiftParent i
  let c := cfLiftChild i
  properB (cfWord j) && properB (cfWord c) &&
    checkLift (cfFix c) (cfWord j) (cfRoots j) (cfRoots c) (cfWord c) (cfLost j c) &&
    decide (cfBound c + ((cfLost j c).map Prod.fst).toFinset.card = cfBound j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cfLiftChecks : (List.range 35).all cfLiftCheck = true := by decide +kernel
theorem cfLift (i : Fin 35)
    (low : Lower true (cfRoots (cfLiftChild i.val)) (cfWord (cfLiftChild i.val)) (cfBound (cfLiftChild i.val))) :
    Lower true (cfRoots (cfLiftParent i.val)) (cfWord (cfLiftParent i.val)) (cfBound (cfLiftParent i.val)) := by
  have h := List.all_eq_true.mp cfLiftChecks i.val (List.mem_range.mpr i.isLt)
  simp only [cfLiftCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have lifted := lift_ok (u:=true) h.1.2 (proper_of _ h.1.1.1) (proper_of _ h.1.1.2) low
  rw [h.2] at lifted
  exact lifted
def cfPermData : Nat := 0x30215a2d08000001810ad068c000000c0856773400006082a4c82c300000040514415d8000001828a20ad400000101491054c00000060848829800000000502414a0000000028120a4800000000c09050a00000082a48827e00000031524413d00000018a92209e4000000c549104ee00000000824826200000000522412880000000201028a800000100850143c000000604280a1a
def cfPermParent (i : Nat) := (cfPermData >>> (61*i)) % 512
def cfPermChild (i : Nat) := (cfPermData >>> (61*i+9)) % 512
def cfPermMoves (i : Nat) : List Move :=
  (List.range ((cfPermData >>> (61*i+18)) % 8)).map fun k =>
    swapRows ((cfPermData >>> (61*i+21+8*k)) % 256)
def cfPermCheck (i : Nat) : Bool :=
  let j := cfPermParent i
  let c := cfPermChild i
  properB (cfWord j) && properB (cfWord c) &&
    checkLift (cfPermMoves i) (cfWord j) (cfRoots j) (cfRoots c) (cfWord c) [] &&
    decide (cfBound c=cfBound j)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cfPermChecks : (List.range 20).all cfPermCheck = true := by decide +kernel
theorem cfPerm (i : Fin 20)
    (low : Lower true (cfRoots (cfPermChild i.val)) (cfWord (cfPermChild i.val)) (cfBound (cfPermChild i.val))) :
    Lower true (cfRoots (cfPermParent i.val)) (cfWord (cfPermParent i.val)) (cfBound (cfPermParent i.val)) := by
  have h := List.all_eq_true.mp cfPermChecks i.val (List.mem_range.mpr i.isLt)
  simp only [cfPermCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have lifted := lift_ok (u:=true) h.1.2 (proper_of _ h.1.1.1) (proper_of _ h.1.1.2) low
  simpa only [List.map_nil,List.toFinset_nil,Finset.card_empty,Nat.add_zero,h.2] using lifted

def cfAData : Nat → Nat
  | 0 => 0x885bec6a8a613fb0aa6214fec0a9c833e32a429867ea6212817ab0ca8884fec0a8885bdb1aa020ddac428a6177314a8984facb192215f320a298120101a014540a87224aa6a2ea719700200001c4c885863c351085d09b0004080001818b1000043fe292217d53d03f8a898dfd4d21dea0e817f53442fea0a0ff4c940bea8e817f50487fea8987f14931fea1261ff414c2dea4a0df54e42bea9e416d52107ec6288774c530bea9843fe544c67ca810df54242bfa8a61fd544c2faa118ff08530fe98e41bd43d035a84215fd4143ff212617d51c82faa2217fd4131dfa1a83fc54443f884887e4c110bea8e873c54487fa42987b4cb20f7192416e52107faa6887d4c510bfa9a83fd524c3dc6490efd0d40fe2a261fe414c2faa6887fd0930bea8443fe544c2fea0997f8c910ffa8a61fe524c2faa1197b10932bea8043bc42502faa3197f54131bca80837d53d0afaa6215754c41fe29261ed21c82faa020df54241ff29221bd4310afaa0217b10920ffa9a21fc424c2fea6a07fd4930ff28a61ff43443fa82985f543429eaa0437f53482faa620df54343fe98a215d53087ea63887f54530b629283fd43482faa720df54f10fe20a617d53887fe42985e54021fe98e81fe524c7fc42987f10931fe28a613f54487fca8885fd413100c00008200162094867ff42fd30fc21fd31ff20ff10fd20ff40fd42fe41fd41fe21fd32ff21fc42fd40fe42fd10fe31fc41fe32ff43fd43ff41fd217df860f8103d22108210cf2ca20e412eb288518804b2000440021bf2a043bc42107baa6217b10821fa208437e52907f483905f15021ee214637e5190b7c8420fe54041bf28885de428c7788520fe10720bf29082e24801f885f883fc85f041b863fc83f641f843bc62fa766114c200c5bf298417e500cafca418770c830be29841f8300803f0cbf0c3f081fa159ba8a86904bd49434439264982411f5350910f090a40884ed4143487a26298221c5324c5210800999000898ef0000514c77e82906e98a61ea42885ea1a417a848876992417e84985fa1a417e84885fa0a61f260907c902217e8090fc982217e86885ea1a437a86886e99263da42905fa1a437e8098f699243ea62886e992617e82995fa02657e8498fa98a4228fa61f4c7e90fd20fa65f441ef1c525098000004714a0a3062003080ae42042dd0520b541cca710d20b541082750c109e43886b50b319e43042750e21ae420c2790c20e521086bd09109f43482dd0530b641082b50a31b6410c2790f219c43442750f21cd320cab50810b6418ca750c20b641ccab10910ac424c354c4319f43442d50430ad420c2b90a31ae42cc6d10520b5418cabd0930b4414c03001050280df087f98ff21fc61f4c3f107f20fc21fcc3e887c32fa43f4cbf197f32fc63f0c3e087d20f863f083e98ff10fc42f7
  | 1 => 0xc5ec9b12a68864f631895344316326c4a9a2117dcd6510910e1ea621264a043f76550544c31c326c0a9a218bd906254d10c38c9b1aa68862f5458a544c23bbb2a228a619a18b6054d10c5ccaa10849846f76548524c23db82ca21263aa10b604c940c5ac9a94a498004426045586a71b50a000280186c4a28b03004801921499068f810900020006038057814586a48800000200080000828b83528f148007c18704800001800100c6059e808002809f8099820057ac9a9261b6a90a498578c8a8263f830a60886bec0a98836eb1884986eea328a613fb0aa02157ac810a619ea1aa0217b6c098a613eb2842985f2c1192213eb2e86885f2c1a1a213eb2e84986bac0a98833fb2a63905d8c4a9a2177310a2984fec2a84653fb1aa1a15f6c098a21b7a9884905f6c0a92613fb02a62157ec890a61b6312a6884fec0a9c857cb04a29867aa6a0e815eb20a2985dec690e413eb288498cfccb20a613f32c84986dec4a9a21e898a60884faca20a613f32842986bea6a1a413e32a64a05dcc5aa2617ab0ca498e7ea92a261f9b0a60885f6c0a1a417db0263904fcca21221afa9c64884fec6a8e413fb1aa021678c8a9a215e322a6884fec0a9e85bbb2a63884faca212613fb1aa020dbac728a616eb1c429857ec6a0e817631282986baa698e817cb04a4985f6c0a8a617db0263a057cc9292615eb0686a0cfec6a8485eda9a60885bac7292613f32c42985bac610a613eb2c82984fec2a9a217cb0442985d8c4a8a61afa9e86886bac0a98433fb02a620ef2c6a8043afa9a628875a84212613f3288498ddac6212413eb2c84984f8caa1a4177b12829867e87a82839fb22a6884fac1a9a437cb0082984faca212216eb188498deac3292217cb0482985eec2a8263eba9a62884fec6a84435e322a2985dac420a616eb1c82986f6c6a80433fb02a610cfec0a9c437ab088498cfaca98e413fb0aa7a05f6c0aa2617b32c628857cc810a617cb04a89875a8621241eba8a62987a8a298a6176b0084994fec0a8c65baa88a2985bec6aa26176b046490ebec6a9a2177b12a2985bac620a613fb2a42986bea699281b7a94a4986daa690e413eb1ea090cfcca20a613eb06a6a0cfccba12613e32a82984fec0a8e873f32c64885dac52a261b7196a090e7aa82a261b6216a09957ec8a8a613eb2ca2984fecaa0a615eb24a49857cc9a92615e32242985bec6a92613fb1aa010cfec6a8e813fb0aa7904feca98e817ab0884885f2c010a617731082984fec6a8885bbb0aa6886f2c6a80833eb2a63a06f6c0a9a217cb0084884facb10a615fb0286215dac5aa261aea9a63904fcca212617bb0aa6885eac32a2636eb1ca89857ac6212813f32e86885d8c4a82633fb0aa1a1df6c0992813fb1aa120ebec0a98433eb1ea0a0df2c021261f9b0262887588499281ec98a6
  | 2 => 0x12018961808799589510c420a5ce8302a418c3e76151314829db82c42a2638b151620c520c68c8a8a621043e75191314829b3a0c6a88410f5d8540c520a58e8b02a418d3870588544c68e39ac22a2418d991510c420ccec4a8a621043d751913108332b16a218a418b951620c420a3ee6b08a8905347458d510800c61a000c988218120200db0020410501c0420004405c11f776354420cf5845448375510c420af990310836f6054831cf151314833e6315120bb588314827f6154830dd545310827d658c720cf95231083766354420dd18d510833e6215131db581520c6bc644c7209f596310833c54cc5209f59431c82be640c620cf951310827e658c520dd547310827f654c720af99031483756354420c7153324c76d5248430db981520c6ed620c720cf150314833d60151319f994314833e54cc420af191310827d650c4209fd95210c33d63151209fd95310833e540c420cf980544c6b86448210bbd89318836c6054831db54921842bc644c620ddd44314827c654c520bb588310837751cc520dd54631082be640c7209fd89510c33d62151319f597328427d6548430af19131482f561cc921cf98454482ed620c620dd545210c2ef624c420cf15231480241bde07e991904c000000844019029000000048027ca818cf95232bea9421ff31883fc63905754c21ff98a41ff32486faa3995d54420bea8e61fd21843fe62107f8c420fe908617d528c3fc63104f95020ff98e417f51482faa2185794c21bea90617950087f8a690ff4c520fe282433c544827ca9885f54720fe98c41fd31083f241085f54810b6a90637d528c7f863907f4c720ff18a417f524c6bca6107fcca10bea94433c544c6f4a010d754c20bea88657651082faa418ff0c520b72906379500c6faa2104f15130bd28063fc31083fca690f7cc931fe18c41fe504867ca810dce0301ed803f843fc43f483fc87f8c7fccbfcc7f887f043f4c7f4cbf8cbfcc3f883f0c7f083f443f0cbf087f487f0c3f4c3fc83f8c1f2890120061016d5b828621241c3d4d4310920
  | _ => 0
def cfAColumns : Nat → Nat
  | 0 => 0x4424124100a008451091110925208c241a7fc01fff87ffffe01fc7f003ff1ffff98c3c7f0a842a132122a00b060a8248a82442d03311c5f83f1ff07ff1fe1f1e3f8e03f8fc0ff87333cf8618383060e1c38738e38f1c73c01041db7600ffffffffff000007fffffffffff80001ffff006586362c58d12076e69a6cc043271e31f680f0ffffc00000fffc07ffffffe00007ff81ff80f81515250a14889244955408134a34d929a02daef8003ffffffffffffffc001fffffffffe07fff40418285262449214b0152aaa482a4d40dd85d07ffffff80ffffffff03fffffc07ffff1ff8ff492a96530a623893c02cb685a1a96c727c43c3ffe03fc07ffe03ffc0fff01f83ffe07efc47c7f0e1c7860f870e1c3ee38e38f8061c30ff7800fffffffff00000003ffffffffe000000fffc008c9927458e448903b99a6980c1c79b08f683b0fffff8000fffffe03fffffc001ffffc0ff83f8420584214922449224555026a53454a4a8556efffe07fffffffffffffff03ffffffffff87fff29d01250a49121c9132c055552ab221a45aec5ff01fffffffff01ffffc0fffffffe03fc7ffc7e852894a6388e2448f00b2cb30590e791be21b00fffff80ff80fffff03ffff01f81fff3fe23f00000000000000000000000006000aa4400a80fffffffffffffffffffffffffbffe03ffc0fc000000000000000000000000009014052020428fffffffffffffffffffffffff7fc1f3f83ec3c00000000000000000000000010882108210112ffffffffffffffffffffffffefe39cf87bd33300000000000000000000000020448401108045ffffffffffffffffffffffffdfd273c777b0cf00000000000000000000000e211ab49304cf40fffffffffffffffffffffff3ffe03fffc00fe000000000000000000000001101502242248c0affffffffffffffffffffffeffe1fffe03ffe1f000000000000000000000020940049089220b4ffffffffffffffffffffffdff9ff3f1fff09fc000000000000000000000044742918258a6391ffffffffffffffffffffffbbc79cf8fc38f7930000000000000000000000078486ad24c24dc0fffffffffffffffffffffff8fff80fffe00fe000000000000000000000001942d41a90932b18ffffffffffffffffffffffe6ff07cff81f8f1c00000000000000000000002a264a4642496692ffffffffffffffffffffffd5f8e73fc71c7e9300000000000000000000004010000009040025ffffffffffffffffffffffbff7fffe3ffff1ff00000000000000000000000000000000001828ffffffffffffffffffffffffffffffffffefbc00000000000000000000000000000000002412ffffffffffffffffffffffffffffffffffdf7300000000000000000000000000000000004205ffffffffffffffffffffffffffffffffffbecf
  | 1 => 0x118c3038e72712772724e92000603186f7e000fffffc000000007ffffffff800000007fff000814b2a248480c94cd492000692580865a80f40e00003fffff8007fffff0007fffe0007f80fe0884211104094802a8800848448112943050c0a1fffc3fff807fffff800ffc7fc01ffff078e1f4424808a1202009002485211212494104250b41ff03fff07fffc7807f8fe3fe3fffe00c679fc42a188463109440141c1304b048c44b018b391fe0fffc0ffc7e387c7c7f1ff1f81c1f839f7931911898033b12649b93934938004c089bf6000fffffffc00000001ffffffffc0000001fff00084814d122228012564a480022926a041700d40ffe00003fffff801ffffc0003ffff801f80fe015c864c9190c9502d6402a41348234e4c68e18001ffe03ffc007f1ffc03fe03fc007f1c78e1c40040000800008000002010802100200001086fe1ff1fffc3fc7ffc03e3f1ffe3f07fe24799f2842a044489442100a1058249048512c09c231e1fe0fe3c3fe3f8e3e31f8fc31f8ff0e1bc6734630100c670989989d2649c200030185eab000ffffff00000001ffffffffff80000007fff000052c988a44806556529001206492c047500b60800000fffffe01fffff800007ffff007f00ff0218a064110e442652001a4385a40a832054e8c7fffe0fff801f1ffe007fffc7fe00e060fcf8c1012
  | _ => 0
def cfABase : Nat → Nat
  | 0 => 0xc84000000041
  | 1 => 0x10c8040072005
  | 2 => 0x10c8410a03a
  | 3 => 0x10c841a203b
  | 4 => 0x1500c8423a19d
  | 5 => 0x150c842f819f
  | 6 => 0x150c8403b61a0
  | 7 => 0x150c0844741a2
  | 8 => 0x1410c845321a4
  | _ => 0
def cfAMeta : Nat → Nat → Nat
  | 0, 3 => 0x1880800000301
  | 1, 5 => 0x4080800020401
  | 1, 4 => 0xb8a84800048f18
  | 1, 3 => 0x2ca30a000cf1a27
  | 2, 3 => 0x308080803060401
  | 3, 6 => 0x30a880803088401
  | 3, 5 => 0x3381818030b0f06
  | 3, 4 => 0x4a8a898033c9a1c
  | 3, 3 => 0x56c182004d82508
  | 4, 7 => 0x574880805720501
  | 4, 6 => 0x58d101005751003
  | 4, 5 => 0x5e01820058f1b06
  | 4, 4 => 0x5f9080805e62601
  | 5, 7 => 0x5fc080805f98501
  | 5, 6 => 0x644a03005fc9009
  | 5, 5 => 0x736285806509b11
  | 5, 4 => 0x78a90380751a603
  | 6, 7 => 0x794080807918501
  | 6, 6 => 0x79c880807949001
  | 7, 8 => 0x79f8808079d0501
  | 7, 7 => 0x868288007a01019
  | 7, 6 => 0xe78396808901b70
  | 7, 5 => 0x1d2fc2600f15a6be
  | 7, 4 => 0x203128501e5fb113
  | 8, 8 => 0x204c8808204a0501
  | 8, 7 => 0x210d2848204d1018
  | 8, 6 => 0x245b30e021239b3d
  | 8, 5 => 0x296f310024af2640
  | 8, 4 => 0x2ba0a85029cf3113
  | _, _ => 0
def cfAChildren : Nat → List Nat
  | 3 => [126, 166, 187, 195]
  | 4 => [10, 26, 38, 49, 52, 53, 121, 181, 195]
  | 5 => [16, 18, 34, 46, 52, 54, 58, 81, 122, 181]
  | 6 => [3, 6, 10, 11, 15, 18, 19, 65, 98]
  | 7 => [5, 21, 38, 39, 42, 46, 47, 133, 146, 181]
  | 8 => [13, 15, 29, 41, 49, 51, 58, 59, 98, 126, 152, 166]
  | _ => []

def cfAIndex (a : Nat) := cfABase a % 512
def cfAColumn (a side v : Nat) : Bits :=
  let index := (cfABase a >>> (26+4*v)) % 16
  if index=0 then 0 else BitVec.ofNat 152
    (packedAt cfAColumns ((cfABase a >>> 9) % 131072 + (index-1)*304 + side*152) 152)
def cfAN (a k : Nat) := cfAMeta a k % 256
def cfAR (a k i : Nat) :=
  let m := cfAMeta a k
  let w := (m >>> 8) % 128
  packedAt cfAData ((m >>> 15) % 1048576 + i*w) w
def cfAI (a k h : Nat) :=
  let m := cfAMeta a k
  let b := (m >>> 35) % 256
  let w := (m >>> 43) % 16
  2*((h/b+packedAt cfAData ((m >>> 47) + (h%b)*w) w) % cfAN a k)
def cfAPoolData : Nat → Nat
  | 0 => 0x1850c190008708000000000000207401000000000051f4401051028811541c0c090c2c00000040c1005502070000000005051c1c01400000000000030a0030000152660c1002802000040c2005d07050090000040c20061c1402000000000000030870300000510345420688200000003100045090070000000e15400a01c1c0000000004520040050000001461020c0801c00040c204650080809000000000000083800c000000000000006002000000000146100201400000000000051a0030840222411740d01c2c0000000006d02070050001850815030201c2400040c2147040530090001000c204590940240000000000100060040000000001c8081c01400000042141c006007000000000000001800800000a5246d21230080000000061440c2001800001030861c1014080061480c25070200428000000004614402006000006142203040502000000000001c20e004000000008d0709004180000000005184200050000000000000c7080c00000000440c20200600000614420308704200000000000040120040000001b4883847c01c00000000000061480300018504308402440240020405a09233c028000000628c412001c0029887022820c0280031462020870c02800014c40a4f410024002988810cf40802800314890d0623802800010620d12828024040a405350433c02c002086029a870c02883100a6a24e1440300029880450430c0280031420490433c028a620c09450413c0300019028016823c0280020c4909a854002864080a93504744030003148315107080280029843020870c0280001043016870c0240029861024823c0280000c410148944024001882029889440288311805a24e144030c520128a08613c0310008c5188e12022130ca864e02120000000000000000000402000008020001120400018e0400020a040000000020a0020800000a0200000204000000000000000200028804000000000000000000000202000080040014943092100c24002906610410384800525046484030900000082b490ce0e000013111278c01c0029066104103848000006a8a26430831494488201c0e160000b3209078c02150c8401800000000000000000000001500084141030a50c0ce8292820c4030a000a4106a304420e629061a08110a543201060000000000000080800000000408000000004080820200000040020800200101003010c002000000000000000000000c20208102000000c102000000000100201081020400200000000000c1020c002080020000000000000000c202104600410061041804104184400408062041882004321004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x20100000000024040000000009010000000000c04000000006002000000000c00400000001e0020000000038008000000000000000000000080400000002e002000000000000000000000600100000000018040000000060010000305060810000000006001000000005800800000241e003000004207800c000000000001000000000040400000000000000000000000000000000000010000000101c0c0000212182040000000018004000000000000000000000000400000982b403000000000180400000000000100000010a080c0000018283030000000000c040000000060010000000000404000000018202000000000000400000000000100000000a0008000000000001000000000100400000000500100000000000000000000003010000000000000000000000000000000000d0040000000104020000000000404000000000301000000000040800000000000100000000000000000000000000000000038008000000000301000000000000400000000000000000000000000000000060010000000018004000000000301000000001800400000000030800470500010308904550080240000000006144048050001850815070300c24000019226304016008000006143081500802000440c21401b44080a0000000061440c200180000044203080160080061440420340d01c2800000000000051a0030000000000d30421c1400000002461430a00600000000000814680100000003946d211f0070c4941502200246c02c0000185241502020080000000000c5d01c0140000004001214807070000000268c1004801800061481c204053009000000000000185200c0000000005d02070050c42409411b4090202c00001850430a402008000000000000146800c01850c20089070500a000000001103080801800000000040831c005000112886508005802400000112430b41f0070001000c2046908402400000000051830a0050000061440470028020000310144014808709000000000000044401000005044e224114608000000000185001201400001850c204020708000000016113040501800001010c290014808000005d22243847c02000000000000020e0030005651035070028024000056510300280708000000000085d01c0140000000000108507040000001000485201c1c01030850542001b00a000000000000083800c0000016949101083070005044a21801602024000000000000616003000000001185100801800000001855030a0060000000001850838014000018510020305008000000000000185800c00061420019031d0090000000001020c01c140000000000044020040000000000000c2800c000614300126409009000000121907083541c0185107008d020500a0000060e148016020200000
  | 2 => 0xc0000037143084841800000022170c004180000000000048000c00000002862030814e428c28ba8400a01c851dd0208024072905740c2009390aa082e3408280038c20b9482083944105c83428280719420b914209390a105d4340828e428eea404400a01c6105ca450824e2082e520d0a0a3894105ca41a0280038c57410200801c8508ae3400240001c6105c8207000e42845718020e520eea404400a000e2082e41a0200721420ba062093948105d43408280708c57520800938c572a08a0802800390a2b8c200838462b950450029c0400000000000000000000000000000000000000000000240400000000240400000000000024040000000060010000000018004000000005001000000000000400000000000000000000000040000000000000000000000000000010c16003000000000100400000000040200000000580080000000001010000000001804000000000101000000005800800000982b003000000000000400000000540100000000180040000000000000000000000c0400000000000100000000018040000000000010000000000000000000006001000000006240800000000300100000000000040000000009010000000018004000000000000000000304000c00000000000000000000780080000000002018000201ad4c1800000002e00200000000180080000000003010000000000000000002436003000000000000400000000090100000000000040000000002010000000000c040000000000000000000000c040000000000000000000000000000000030902000000001500400000000300100000000000000000000000000000000000404000000000001000000000000400000000000000000450d800c00000000010100000000008080000000000010000000001804000000006001000000000240400000000020100000000800080000000100020000000000000000010c10003000000606080c00000000000000000000210080000000060010000000001804000008c13003000000000c00400000d1182030000000000004000120c16004000000000000000000000000100000000580080000000000000000000018004000000000000000000000140400000000300100000c60a1010000000c2020300000010a080c00000000000100000000210080000000000010000000000404000000000000000000001800400001182e0030000000000004000000000000000000000c0040000000000000000002101c0c0000000003010000000000000000000000001000000000000000000000600100000000a000800000000030100000000010040000000004010000000001004000000000000000000000000000000000000100000000024040000000000010000000018004000011828003000000001800400
  | 3 => 0x15c1808208185848a081400000000000000000060100000000000000678a1010000000000000015e0800300000000000000000000000000000000006e0c0210400000240a0401ba5080810000011028100000000001000000000000000004000800000000000000004860200000000000000000000040000000000000000586020001ba10006000440b080c00000000008000000000000000000000003438004100000000300800e181000400000000000003440b081030704000828000000000000000000c02000070c000c30906020828000000000000021c00206000000004040370894102000000000010000000000000000000404000001c30100ce1228204000000002020000000000000000000000000000000000000000000000000000000070c0400200000000601000000008040000040040800000000808000000040200000000a0200000800408000000000b1840810000000a1859032018000718510108800200000000000108000c000000000000204080000000005dc30810000000028112708140000000005115081001c60c508428100240000000021dc3001000071820c8004042000000000038410010000000a0271050818000000002710508140000005103081001801c604314a08020240000000002200041000000008491830014000000000a04414100007185102200042001c60810f728400240000000004dc3081001c60c1dc408800240000000037043081000000001440c2281400000000050579c1000000000510c0201400000171888c18018000000a188081801801c6144080dc3042400000002050170c1400179c4143081002000000375430800418718513720a04200280000000000dc4080c0007183dc5081002000000000970c0041400000005c4141001400000029c5100041801c60c510228100240000000844dc3001400000001050012014718510a0c10022028000001718590a881800000000370c008100000000845dc3001401c60b710304020240000000dc284300140007183dc4081002000179c510308004200000000003dc408100000000037101081001c6144081dc300240000185908281801c0000000037100081000179c414308004200000000000144280
  | _ => 0

def cfAPoolMeta : Nat → Nat → Nat
  | 0, 3 => 8
  | 1, 5 => 2056
  | 1, 4 => 4104
  | 1, 3 => 53256
  | 2, 3 => 133128
  | 3, 6 => 135192
  | 3, 5 => 141340
  | 3, 4 => 184340
  | 3, 3 => 327702
  | 4, 7 => 372768
  | 4, 6 => 380986
  | 4, 5 => 425498
  | 4, 4 => 465416
  | 5, 7 => 467488
  | 5, 6 => 475711
  | 5, 5 => 620832
  | 5, 4 => 760072
  | 6, 7 => 766252
  | 6, 6 => 777525
  | 7, 8 => 791056
  | 7, 7 => 795204
  | 7, 6 => 1230410
  | 7, 5 => 3352114
  | 7, 4 => 5784080
  | 8, 8 => 5861900
  | 8, 7 => 5865018
  | 8, 6 => 6221380
  | 8, 5 => 7283243
  | 8, 4 => 7987720
  | _, _ => 0

def cfAPoolCode (a k i : Nat) :=
  let m := cfAPoolMeta a k
  let width := m % 256
  packedAt cfAPoolData (m/256+i*width) width

def cfAPoolTip (a k i : Nat) :=
  let d := cfBound (cfAIndex a)-1-k
  let code := cfAPoolCode a k i
  let entries := (List.range (code % 256)).foldl (fun out j =>
    let p := code >>> (8+(4+d)*j)
    out ||| (((p % 16) ||| (((p >>> 4) % (2^d)) <<< 9)) <<< ((9+d)*j))) 0
  2 * ((code % 256) ||| (entries <<< 8))

def cfAAtlas (a : Nat) : Atlas :=
  ⟨cfBound (cfAIndex a)-1,rawDecor (cfMask (cfAIndex a)) (cfAColumn a 0) (cfAColumn a 1),
    cfWord (cfAIndex a),cfAN a,cfAR a,cfAPoolTip a,cfAI a⟩

def cfChildDomain (a j : Nat) : Sig :=
  if h : j < (cfAChildren a).length then cfDomain ((cfAChildren a)[j]) else one

def cfChildBound (a j : Nat) : Nat :=
  if h : j < (cfAChildren a).length then cfBound ((cfAChildren a)[j]) else 0

noncomputable def cfAStaticCheck (a k i : Nat) : Bool :=
  poolCheckRow (cfChildDomain a) (cfChildBound a) (cfAAtlas a) k i

theorem cfAStaticReady (a : Nat) (pr : proper (target (cfAAtlas a)))
    (pairs : properPairs (target (cfAAtlas a)) (asRow (cfAColumn a 0)) (asRow (cfAColumn a 1)))
    (slices : ∀ j ∈ cfAChildren a, Slice true (roots (cfAAtlas a))
      (target (cfAAtlas a)) (cfDomain j) (cfBound j)) :
    PoolReady (cfChildDomain a) (cfChildBound a) (cfAAtlas a)
      (asRow (cfAColumn a 0)) (asRow (cfAColumn a 1)) := by
  refine ⟨pairs, raw_faithful _ _ _, ?_⟩
  intro k i hi
  constructor
  · simp [infoTerminal, tip, cfAAtlas, cfAPoolTip]
  · intro spec hs
    by_cases h : spec.1 < (cfAChildren a).length
    · simpa only [cfChildDomain, cfChildBound, dite_eq_left h] using
        slices ((cfAChildren a)[spec.1]) (List.getElem_mem h)
    · simpa only [cfChildDomain, cfChildBound, dite_eq_right h] using zeroSlice (raw:=roots (cfAAtlas a)) pr

noncomputable def cfAStaticBlock (a k start len : Nat) : Bool :=
  (List.range len).all (fun i => cfAStaticCheck a k (start+i))

theorem cfAStaticBlockOk {a k start len : Nat} (h : cfAStaticBlock a k start len = true) :
    PoolInterval (cfChildDomain a) (cfChildBound a) (cfAAtlas a) k start len := by
  intro i lo hi
  have hh := List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega))
  change cfAStaticCheck a k (start+(i-start)) = true at hh
  rw [Nat.add_sub_of_le lo] at hh
  exact hh
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cfASetupFacts (a : Fin 9) :
    let g := cfAAtlas a.val
    let j := cfAIndex a.val
    (((((((properPairs (target g) (asRow (cfAColumn a.val 0)) (asRow (cfAColumn a.val 1)) ∧
      vals g (top g) 0 = roots g) ∧ 0 < count g (top g)) ∧ properB (target g) = true) ∧
      checkEssential (target g) (roots g) (cfWitnesses j) = true) ∧
      (cfWitnesses j).map Prod.fst = roots g) ∧ top g+1=cfBound j) ∧ roots g=cfRoots j) := by
  unfold properPairs
  fin_cases a <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cfAFrozenCore (a : Fin 9)
    (slices : ∀ j ∈ cfAChildren a.val, Slice true (roots (cfAAtlas a.val))
      (target (cfAAtlas a.val)) (cfDomain j) (cfBound j))
    (complete : PoolComplete (cfChildDomain a.val) (cfChildBound a.val) (cfAAtlas a.val)) :
    Lower true (cfRoots (cfAIndex a.val)) (cfWord (cfAIndex a.val)) (cfBound (cfAIndex a.val)) := by
  rcases cfASetupFacts a with ⟨⟨⟨⟨⟨⟨⟨hp,hr⟩,hn⟩,hpr⟩,he⟩,hname⟩,hbound⟩,hroots⟩
  have pr : proper (target (cfAAtlas a.val)) := proper_of _ hpr
  have ready : PoolReady (cfChildDomain a.val) (cfChildBound a.val) (cfAAtlas a.val)
      (asRow (cfAColumn a.val 0)) (asRow (cfAColumn a.val 1)) := cfAStaticReady a.val pr hp slices
  have low : Lower true (roots (cfAAtlas a.val)) (target (cfAAtlas a.val)) (top (cfAAtlas a.val)+1) :=
    poolFrozen ready complete hr hn (cfWitnesses (cfAIndex a.val)) pr he hname
  rw [←hroots, ←hbound]
  exact low

def cfAChunks (a k : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | start, len::lens => cfAStaticBlock a k start len = true ∧ cfAChunks a k (start+len) lens

theorem cfAChunksOk {a k start : Nat} {lens : List Nat} (h : cfAChunks a k start lens) :
    PoolInterval (cfChildDomain a) (cfChildBound a) (cfAAtlas a) k start lens.sum := by
  induction lens generalizing start with
  | nil => intro i lo hi; simp at hi; omega
  | cons n ns ih =>
    have hh : cfAStaticBlock a k start n = true ∧ cfAChunks a k (start+n) ns := h
    exact poolConcat (cfAStaticBlockOk hh.1) (ih hh.2)

def cfAChunkLens (a k : Nat) : List Nat :=
  List.replicate (cfAN a k / 8) 8 ++ [cfAN a k % 8]

theorem cfAChunkSum (a k : Nat) : (cfAChunkLens a k).sum = count (cfAAtlas a) k := by
  change (cfAChunkLens a k).sum = cfAN a k
  simp only [cfAChunkLens,List.sum_append,List.sum_replicate_nat,List.sum_cons,List.sum_nil,Nat.add_zero]
  simpa only [Nat.mul_comm] using Nat.div_add_mod (cfAN a k) 8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof0 (k : Fin 9) : cfAChunks 0 k.val 0 (cfAChunkLens 0 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof1 (k : Fin 9) : cfAChunks 1 k.val 0 (cfAChunkLens 1 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof2 (k : Fin 9) : cfAChunks 2 k.val 0 (cfAChunkLens 2 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof3 (k : Fin 9) : cfAChunks 3 k.val 0 (cfAChunkLens 3 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof4 (k : Fin 9) : cfAChunks 4 k.val 0 (cfAChunkLens 4 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof5 (k : Fin 9) : cfAChunks 5 k.val 0 (cfAChunkLens 5 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof6 (k : Fin 9) : cfAChunks 6 k.val 0 (cfAChunkLens 6 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof7 (k : Fin 9) : cfAChunks 7 k.val 0 (cfAChunkLens 7 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem cfAProof8 (k : Fin 9) : cfAChunks 8 k.val 0 (cfAChunkLens 8 k.val) := by
  fin_cases k
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | decide +kernel

theorem cfATopLimit (a : Fin 9) : top (cfAAtlas a.val) < 9 := by
  fin_cases a <;> decide +kernel

theorem cfAProofChunks (a k : Fin 9) : cfAChunks a.val k.val 0 (cfAChunkLens a.val k.val) := by
  fin_cases a
  · exact cfAProof0 k
  · exact cfAProof1 k
  · exact cfAProof2 k
  · exact cfAProof3 k
  · exact cfAProof4 k
  · exact cfAProof5 k
  · exact cfAProof6 k
  · exact cfAProof7 k
  · exact cfAProof8 k

theorem cfAComplete (a : Fin 9) : PoolComplete (cfChildDomain a.val) (cfChildBound a.val) (cfAAtlas a.val) := by
  intro k hk i hi
  have lim := cfATopLimit a
  have chunks := cfAProofChunks a (⟨k, by omega⟩ : Fin 9)
  have large : i < 0 + (cfAChunkLens a.val k).sum := by simpa only [Nat.zero_add,cfAChunkSum] using hi
  exact cfAChunksOk chunks i (Nat.zero_le i) large

theorem cfAFrozen (a : Fin 9)
    (slices : ∀ j ∈ cfAChildren a.val, Slice true (roots (cfAAtlas a.val))
      (target (cfAAtlas a.val)) (cfDomain j) (cfBound j)) :
    Lower true (cfRoots (cfAIndex a.val)) (cfWord (cfAIndex a.val)) (cfBound (cfAIndex a.val)) :=
  cfAFrozenCore a slices (cfAComplete a)

abbrev CFLow (j : Nat) := Lower true (cfRoots j) (cfWord j) (cfBound j)

def cfCrossCheck (j : Nat) (raw : List Sig) (T : Sig) : Bool :=
  properB (cfWord j) && (movedWord (cfFix j) (cfDomain j) == one) &&
    checkMap (cfFix j) raw T (cfRoots j) (cfWord j)

theorem cfCrossSlice (j : Nat) {raw T} (h : cfCrossCheck j raw T = true) (low : CFLow j) :
    Slice true raw T (cfDomain j) (cfBound j) := by
  simp only [cfCrossCheck,Bool.and_eq_true,beq_iff_eq] at h
  exact cfSlice j h.2 h.1.2 h.1.1 low

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cfAcross (a : Nat) : Bool :=
  (cfAChildren a).all fun j => cfCrossCheck j (cfRoots (cfAIndex a)) (cfWord (cfAIndex a))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cfAcrossChecks (a : Fin 9) : cfAcross a.val = true := by
  fin_cases a <;> decide +kernel

theorem cfAcrossSlice (a : Fin 9) (j : Nat) (hj : j ∈ cfAChildren a.val) (low : CFLow j) :
    Slice true (roots (cfAAtlas a.val)) (target (cfAAtlas a.val)) (cfDomain j) (cfBound j) := by
  have h := List.all_eq_true.mp (cfAcrossChecks a) j hj
  rw [(cfASetupFacts a).2]
  exact cfCrossSlice j h low

def cfBounds : List Nat → Prop
  | [] => True
  | j::js => CFLow j ∧ cfBounds js

theorem cfBoundMember {js : List Nat} (bounds : cfBounds js) {j : Nat} (h : j ∈ js) : CFLow j := by
  induction js with
  | nil => simp at h
  | cons c rest ih =>
    have pf : CFLow c ∧ cfBounds rest := bounds
    rcases List.mem_cons.mp h with rfl | ht
    · exact pf.1
    · exact ih pf.2 ht

theorem cfFreezeIndex (a : Fin 9) (j : Nat) (he : cfAIndex a.val = j) (cs : List Nat)
    (same : cfAChildren a.val = cs) (children : cfBounds cs) : CFLow j := by
  have all : cfBounds (cfAChildren a.val) := same.symm ▸ children
  exact he ▸ cfAFrozen a (fun c hc => cfAcrossSlice a c hc (cfBoundMember all hc))

theorem cfLiftIndex (i : Fin 35) (j c : Nat) (hp : cfLiftParent i.val = j)
    (hc : cfLiftChild i.val = c) (low : CFLow c) : CFLow j := by
  subst j
  subst c
  exact cfLift i low

theorem cfPermIndex (i : Fin 20) (j c : Nat) (hp : cfPermParent i.val = j)
    (hc : cfPermChild i.val = c) (low : CFLow c) : CFLow j := by
  subst j
  subst c
  exact cfPerm i low

theorem boundcf65 : CFLow 65 :=
  cfFreezeIndex ⟨0,by decide⟩ 65 rfl [] (by decide +kernel) True.intro
theorem boundcf81 : CFLow 81 := cfPermIndex ⟨3,by decide⟩ 81 65 rfl rfl boundcf65
theorem boundcf1 : CFLow 1 := cfLiftIndex ⟨0,by decide⟩ 1 81 rfl rfl boundcf81
theorem boundcf3 : CFLow 3 := cfLiftIndex ⟨1,by decide⟩ 3 65 rfl rfl boundcf65
theorem boundcf5 : CFLow 5 :=
  cfFreezeIndex ⟨1,by decide⟩ 5 rfl [] (by decide +kernel) True.intro
theorem boundcf6 : CFLow 6 := cfLiftIndex ⟨2,by decide⟩ 6 65 rfl rfl boundcf65
theorem boundcf119 : CFLow 119 := cfPermIndex ⟨5,by decide⟩ 119 65 rfl rfl boundcf65
theorem boundcf9 : CFLow 9 := cfLiftIndex ⟨3,by decide⟩ 9 119 rfl rfl boundcf119
theorem boundcf121 : CFLow 121 := cfPermIndex ⟨6,by decide⟩ 121 65 rfl rfl boundcf65
theorem boundcf10 : CFLow 10 := cfLiftIndex ⟨4,by decide⟩ 10 121 rfl rfl boundcf121
theorem boundcf122 : CFLow 122 := cfPermIndex ⟨7,by decide⟩ 122 65 rfl rfl boundcf65
theorem boundcf11 : CFLow 11 := cfLiftIndex ⟨5,by decide⟩ 11 122 rfl rfl boundcf122
theorem boundcf126 : CFLow 126 := cfPermIndex ⟨8,by decide⟩ 126 65 rfl rfl boundcf65
theorem boundcf13 : CFLow 13 := cfLiftIndex ⟨6,by decide⟩ 13 126 rfl rfl boundcf126
theorem boundcf98 : CFLow 98 := cfPermIndex ⟨4,by decide⟩ 98 65 rfl rfl boundcf65
theorem boundcf15 : CFLow 15 := cfLiftIndex ⟨7,by decide⟩ 15 98 rfl rfl boundcf98
theorem boundcf16 : CFLow 16 := cfLiftIndex ⟨8,by decide⟩ 16 81 rfl rfl boundcf81
theorem boundcf17 : CFLow 17 := cfLiftIndex ⟨9,by decide⟩ 17 119 rfl rfl boundcf119
theorem boundcf18 : CFLow 18 := cfLiftIndex ⟨10,by decide⟩ 18 122 rfl rfl boundcf122
theorem boundcf19 : CFLow 19 := cfLiftIndex ⟨11,by decide⟩ 19 121 rfl rfl boundcf121
theorem boundcf133 : CFLow 133 := cfPermIndex ⟨9,by decide⟩ 133 65 rfl rfl boundcf65
theorem boundcf21 : CFLow 21 := cfLiftIndex ⟨12,by decide⟩ 21 133 rfl rfl boundcf133
theorem boundcf22 : CFLow 22 := cfLiftIndex ⟨13,by decide⟩ 22 65 rfl rfl boundcf65
theorem boundcf25 : CFLow 25 := cfLiftIndex ⟨14,by decide⟩ 25 133 rfl rfl boundcf133
theorem boundcf26 : CFLow 26 := cfPermIndex ⟨0,by decide⟩ 26 5 rfl rfl boundcf5
theorem boundcf152 : CFLow 152 := cfPermIndex ⟨12,by decide⟩ 152 65 rfl rfl boundcf65
theorem boundcf29 : CFLow 29 := cfLiftIndex ⟨15,by decide⟩ 29 152 rfl rfl boundcf152
theorem boundcf30 : CFLow 30 := cfPermIndex ⟨1,by decide⟩ 30 5 rfl rfl boundcf5
theorem boundcf146 : CFLow 146 := cfPermIndex ⟨10,by decide⟩ 146 65 rfl rfl boundcf65
theorem boundcf33 : CFLow 33 := cfLiftIndex ⟨16,by decide⟩ 33 146 rfl rfl boundcf146
theorem boundcf34 : CFLow 34 := cfLiftIndex ⟨17,by decide⟩ 34 81 rfl rfl boundcf81
theorem boundcf148 : CFLow 148 := cfPermIndex ⟨11,by decide⟩ 148 65 rfl rfl boundcf65
theorem boundcf35 : CFLow 35 := cfLiftIndex ⟨18,by decide⟩ 35 148 rfl rfl boundcf148
theorem boundcf181 : CFLow 181 := cfPermIndex ⟨14,by decide⟩ 181 65 rfl rfl boundcf65
theorem boundcf38 : CFLow 38 := cfLiftIndex ⟨19,by decide⟩ 38 181 rfl rfl boundcf181
theorem boundcf39 : CFLow 39 := cfLiftIndex ⟨20,by decide⟩ 39 133 rfl rfl boundcf133
theorem boundcf41 : CFLow 41 := cfLiftIndex ⟨21,by decide⟩ 41 98 rfl rfl boundcf98
theorem boundcf42 : CFLow 42 := cfPermIndex ⟨2,by decide⟩ 42 5 rfl rfl boundcf5
theorem boundcf45 : CFLow 45 := cfLiftIndex ⟨22,by decide⟩ 45 148 rfl rfl boundcf148
theorem boundcf46 : CFLow 46 := cfLiftIndex ⟨23,by decide⟩ 46 181 rfl rfl boundcf181
theorem boundcf47 : CFLow 47 := cfLiftIndex ⟨24,by decide⟩ 47 146 rfl rfl boundcf146
theorem boundcf195 : CFLow 195 := cfPermIndex ⟨16,by decide⟩ 195 65 rfl rfl boundcf65
theorem boundcf49 : CFLow 49 := cfLiftIndex ⟨25,by decide⟩ 49 195 rfl rfl boundcf195
theorem boundcf51 : CFLow 51 := cfLiftIndex ⟨26,by decide⟩ 51 152 rfl rfl boundcf152
theorem boundcf52 : CFLow 52 := cfLiftIndex ⟨27,by decide⟩ 52 181 rfl rfl boundcf181
theorem boundcf53 : CFLow 53 := cfLiftIndex ⟨28,by decide⟩ 53 121 rfl rfl boundcf121
theorem boundcf54 : CFLow 54 := cfLiftIndex ⟨29,by decide⟩ 54 122 rfl rfl boundcf122
theorem boundcf55 : CFLow 55 := cfLiftIndex ⟨30,by decide⟩ 55 119 rfl rfl boundcf119
theorem boundcf58 : CFLow 58 :=
  cfFreezeIndex ⟨2,by decide⟩ 58 rfl [] (by decide +kernel) True.intro
theorem boundcf166 : CFLow 166 := cfPermIndex ⟨13,by decide⟩ 166 65 rfl rfl boundcf65
theorem boundcf187 : CFLow 187 := cfPermIndex ⟨15,by decide⟩ 187 65 rfl rfl boundcf65
theorem boundcf59 : CFLow 59 :=
  cfFreezeIndex ⟨3,by decide⟩ 59 rfl [126, 166, 187, 195] (by decide +kernel) ⟨boundcf126, boundcf166, boundcf187, boundcf195, True.intro⟩
theorem boundcf413 : CFLow 413 :=
  cfFreezeIndex ⟨4,by decide⟩ 413 rfl [10, 26, 38, 49, 52, 53, 121, 181, 195] (by decide +kernel) ⟨boundcf10, boundcf26, boundcf38, boundcf49, boundcf52, boundcf53, boundcf121, boundcf181, boundcf195, True.intro⟩
theorem boundcf410 : CFLow 410 := cfPermIndex ⟨17,by decide⟩ 410 413 rfl rfl boundcf413
theorem boundcf411 : CFLow 411 := cfLiftIndex ⟨31,by decide⟩ 411 21 rfl rfl boundcf21
theorem boundcf412 : CFLow 412 := cfLiftIndex ⟨32,by decide⟩ 412 6 rfl rfl boundcf6
theorem boundcf414 : CFLow 414 := cfLiftIndex ⟨33,by decide⟩ 414 30 rfl rfl boundcf30
theorem boundcf415 : CFLow 415 :=
  cfFreezeIndex ⟨5,by decide⟩ 415 rfl [16, 18, 34, 46, 52, 54, 58, 81, 122, 181] (by decide +kernel) ⟨boundcf16, boundcf18, boundcf34, boundcf46, boundcf52, boundcf54, boundcf58, boundcf81, boundcf122, boundcf181, True.intro⟩
theorem boundcf416 : CFLow 416 :=
  cfFreezeIndex ⟨6,by decide⟩ 416 rfl [3, 6, 10, 11, 15, 18, 19, 65, 98] (by decide +kernel) ⟨boundcf3, boundcf6, boundcf10, boundcf11, boundcf15, boundcf18, boundcf19, boundcf65, boundcf98, True.intro⟩
theorem boundcf418 : CFLow 418 :=
  cfFreezeIndex ⟨7,by decide⟩ 418 rfl [5, 21, 38, 39, 42, 46, 47, 133, 146, 181] (by decide +kernel) ⟨boundcf5, boundcf21, boundcf38, boundcf39, boundcf42, boundcf46, boundcf47, boundcf133, boundcf146, boundcf181, True.intro⟩
theorem boundcf417 : CFLow 417 := cfPermIndex ⟨19,by decide⟩ 417 418 rfl rfl boundcf418
theorem boundcf419 : CFLow 419 := cfPermIndex ⟨18,by decide⟩ 419 416 rfl rfl boundcf416
theorem boundcf420 : CFLow 420 :=
  cfFreezeIndex ⟨8,by decide⟩ 420 rfl [13, 15, 29, 41, 49, 51, 58, 59, 98, 126, 152, 166] (by decide +kernel) ⟨boundcf13, boundcf15, boundcf29, boundcf41, boundcf49, boundcf51, boundcf58, boundcf59, boundcf98, boundcf126, boundcf152, boundcf166, True.intro⟩
theorem boundcf421 : CFLow 421 := cfLiftIndex ⟨34,by decide⟩ 421 59 rfl rfl boundcf59
def cfHighIndices : List Nat := [1, 3, 5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 22, 25, 26, 29, 30, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 59, 65, 81, 98, 119, 121, 122, 126, 133, 146, 148, 152, 166, 181, 187, 195, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem cfCountOrHigh : (List.range 422).all (fun j => cfCount j || cfHighIndices.contains j) = true := by
  decide +kernel

private theorem cfHighBounds : cfBounds cfHighIndices :=
  ⟨boundcf1, boundcf3, boundcf5, boundcf6, boundcf9, boundcf10, boundcf11, boundcf13, boundcf15, boundcf16,
  boundcf17, boundcf18, boundcf19, boundcf21, boundcf22, boundcf25, boundcf26, boundcf29, boundcf30, boundcf33,
  boundcf34, boundcf35, boundcf38, boundcf39, boundcf41, boundcf42, boundcf45, boundcf46, boundcf47, boundcf49,
  boundcf51, boundcf52, boundcf53, boundcf54, boundcf55, boundcf58, boundcf59, boundcf65, boundcf81, boundcf98,
  boundcf119, boundcf121, boundcf122, boundcf126, boundcf133, boundcf146, boundcf148, boundcf152, boundcf166, boundcf181,
  boundcf187, boundcf195, boundcf410, boundcf411, boundcf412, boundcf413, boundcf414, boundcf415, boundcf416, boundcf417,
  boundcf418, boundcf419, boundcf420, boundcf421, True.intro⟩

theorem cfLower (j : Nat) (hj : j < 422) : Lower true (cfRoots j) (cfWord j) (cfBound j) := by
  have h := List.all_eq_true.mp cfCountOrHigh j (List.mem_range.mpr hj)
  rcases Bool.or_eq_true_iff.mp h with hcount | hhigh
  · exact cfCountBound j hj hcount
  exact cfBoundMember cfHighBounds (List.contains_iff_mem.mp hhigh)

theorem cfGlobalCut (j : Nat) (hj : j < 422) :
    Slice true cfGlobalRoots cfGlobalTarget (cfDomain j) (cfBound j) :=
  cfGlobalSlice j hj (cfLower j hj)
def sigmaSteps : List Move := [swapRows 48, swapRows 33]
def sigmaWord (x : Sig) : Sig := movedWord sigmaSteps.reverse x

theorem sigmaCoordinates : inputs.map sigmaWord = [
    inputs.getD 3 zero, inputs.getD 2 zero, inputs.getD 1 zero, inputs.getD 0 zero,
    inputs.getD 4 zero, inputs.getD 5 zero, inputs.getD 6 zero, inputs.getD 7 zero,
    inputs.getD 8 zero] := by decide +kernel

theorem sigmaAgainstGlobal : autoOK cfGlobalTarget sigmaSteps = true := by decide +kernel

private theorem sigmaDouble : composedOK sigmaSteps.reverse sigmaSteps.reverse = true := by
  decide +kernel

theorem sigmaInvolutive (x : Sig) : sigmaWord (sigmaWord x) = x := by
  apply bit_ext
  intro r
  simp only [sigmaWord, bit_moved, composed_id sigmaDouble]

theorem sigmaImpossible {u T k} {xs : List Sig} (ok : autoOK T sigmaSteps = true) :
    Impossible u T k (xs.map sigmaWord).toFinset ↔ Impossible u T k xs.toFinset := by
  constructor
  · intro h
    have hh := rotate_excluded h sigmaSteps ok
    change Impossible u T k ((xs.map sigmaWord).map sigmaWord).toFinset at hh
    simpa only [List.map_map, Function.comp_def, sigmaInvolutive, List.map_id_fun', id_eq] using hh
  · intro h
    exact rotate_excluded h sigmaSteps ok

def directLookup (g : Atlas) (k : Nat) (xs : List Sig) : List (List Sig) :=
  links g k (keySet xs)

theorem directLookup_ok {g k} (closed : ∀ i < count g k,
    Impossible true (target g) k (vals g k i).toFinset) {xs ys}
    (h : ys ∈ directLookup g k xs) : Impossible true (target g) k ys.toFinset := by
  simp only [directLookup, links] at h
  split at h
  next hi =>
    obtain rfl := List.mem_singleton.mp h
    exact variant_ok (closed _ hi) _
  next => simp at h

def sigmaCandidate (reflected : Bool) (xs : List Sig) : List Sig :=
  if reflected then xs.map sigmaWord else xs

theorem sigmaCandidate_ok {T k xs} (ok : autoOK T sigmaSteps = true)
    (closed : Impossible true T k xs.toFinset) (reflected : Bool) :
    Impossible true T k (sigmaCandidate reflected xs).toFinset := by
  cases reflected
  · exact closed
  · exact (sigmaImpossible ok).mpr closed

def sigmaLookup (g : Atlas) (k : Nat) (xs : List Sig) : List (List Sig) :=
  let h := keySet xs
  let m := keySet (xs.map sigmaWord)
  let reversed := Nat.blt m h
  let code := locate g k (if reversed then m else h)
  let row := code / 2
  if row < count g k then
    let twist := (code % 2 == 1) != reversed
    let ws := vals g k row
    sigmaCandidate twist ws :: (if h == m then [sigmaCandidate (!twist) ws] else [])
  else []

theorem sigmaLookup_ok {g k} (ok : autoOK (target g) sigmaSteps = true)
    (closed : ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset) {xs ys}
    (h : ys ∈ sigmaLookup g k xs) : Impossible true (target g) k ys.toFinset := by
  let key := keySet xs
  let mirror := keySet (xs.map sigmaWord)
  let reversed := Nat.blt mirror key
  let code := locate g k (if reversed then mirror else key)
  let row := code / 2
  let twist := (code % 2 == 1) != reversed
  let ws := vals g k row
  change ys ∈ (if row < count g k then
    sigmaCandidate twist ws :: (if key == mirror then [sigmaCandidate (!twist) ws] else []) else []) at h
  by_cases hi : row < count g k
  · rw [ite_eq_left hi] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact sigmaCandidate_ok ok (closed row hi) twist
    · by_cases ht : (key == mirror) = true
      · rw [ite_eq_left ht] at h
        obtain rfl := List.mem_singleton.mp h
        exact sigmaCandidate_ok ok (closed row hi) (!twist)
      · simp only [ite_eq_right ht, List.not_mem_nil] at h
  · simp only [ite_eq_right hi, List.not_mem_nil] at h

abbrev DynamicPools := Nat → Decor → Decor → Bool → Bool → List BoundPool

noncomputable def dynamicPair (u : Bool) (cap : Nat) (ws : List Decor)
    (pools : DynamicPools) (lookup : List Sig → List (List Sig))
    (a b : Decor) (op : Nat) : Bool :=
  let test := fun ka kb =>
    let next := fun _ => lookup (moveFront ws op a b ka kb)
    evalMove (cap,ws.length,ws,preCov u ws,pools op a b ka kb,next)
      op a b (dbin op a b) ka kb
  test false false && test true false && test false true && test true true

noncomputable def quickDynamicPair (u : Bool) (cap : Nat) (ws : List Decor)
    (pools : DynamicPools) (lookup : List Sig → List (List Sig))
    (a b : Decor) (op : Nat) : Bool :=
  quickPairN (cap,ws.length,ws,preCov u ws,[],fun _ => []) a b op ||
    dynamicPair u cap ws pools lookup a b op

theorem quickDynamicPair_at {u cap ws pools lookup a b op}
    (checks : quickDynamicPair u cap ws pools lookup a b op = true) (ka kb : Bool) :
    evalMove (cap,ws.length,ws,preCov u ws,pools op a b ka kb,
      fun _ => lookup (moveFront ws op a b ka kb)) op a b (dbin op a b) ka kb = true := by
  rcases Bool.or_eq_true_iff.mp checks with quick | full
  · have checked :
        quickPairN (cap,ws.length,ws,preCov u ws,pools op a b ka kb,
          fun _ => lookup (moveFront ws op a b ka kb)) a b op = true := quick
    rw [quickPairN_eq] at checked
    exact testPair_at (quickPair_ok checked) ka kb
  · simp only [dynamicPair,Bool.and_eq_true] at full
    cases ka <;> cases kb <;>
      first | exact full.1.1.1 | exact full.1.2 | exact full.1.1.2 | exact full.2

noncomputable def quickDynamicTest (u : Bool) (cap : Nat) (ws : List Decor)
    (pools : DynamicPools) (lookup : List Sig → List (List Sig)) : List Decor → Bool
  | [] => true
  | a :: bs =>
    allD (fun b => opsAll u (quickDynamicPair u cap ws pools lookup a b)) bs &&
      quickDynamicTest u cap ws pools lookup bs

theorem quickDynamicBinary {u cap ws pools lookup todo}
    (checks : quickDynamicTest u cap ws pools lookup todo = true)
    {a b : Decor} (ha : a ∈ todo) (hb : b ∈ todo) (ne : a ≠ b) :
    (∀ op, Model.allowed u op → quickDynamicPair u cap ws pools lookup a b op = true) ∨
      (∀ op, Model.allowed u op → quickDynamicPair u cap ws pools lookup b a op = true) := by
  induction todo with
  | nil => simp at ha
  | cons w tail ih =>
    simp only [quickDynamicTest,Bool.and_eq_true,allD_eq,opsAll_eq,List.all_eq_true] at checks
    rcases List.mem_cons.mp ha with rfl | haTail
    · have hbTail := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl fun op allowed => checks.1 b hbTail op (opsOf_mem allowed)
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr fun op allowed => checks.1 a haTail op (opsOf_mem allowed)
      · exact ih checks.2 haTail hbTail

theorem quickDynamicNode_sound {u raw T r s ws pools lookup cap}
    (pairs : properPairs T r s) (faith : ∀ w ∈ ws, faithful r s w)
    (nd : (ws.map Prod.fst).Nodup) (out : T ∉ ws.map Prod.fst)
    (pv : ∀ a ∈ ws, ∀ b ∈ ws, ∀ op, Model.allowed u op → ∀ ka kb,
      ∀ p ∈ pools op a b ka kb, ValidPool u raw T p)
    (lv : ∀ child xs, xs ∈ lookup child → Impossible u T (cap-1) xs.toFinset)
    (checks : quickDynamicTest u cap ws pools lookup ws = true) :
    Impossible u T cap (ws.map Prod.fst).toFinset := by
  by_cases hc : cap=0
  · intro k hk h
    have ke : k=0 := by omega
    subst k
    generalize he : (ws.map Prod.fst).toFinset = S at h
    have hS := h.1
    exact out (List.mem_toFinset.mp (by rw [he,hS]; exact Finset.mem_singleton_self _))
  have hc' : 0<cap := by omega
  apply enum_step nd out
  intro a ha b hb op allowed ka kb ne fresh pro len
  obtain ⟨a,haW,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hbW,rfl⟩ := List.mem_map.mp hb
  have ab : a ≠ b := fun eq => ne (congrArg Prod.fst eq)
  have close (a b : Decor) (op : Nat) (aa : a ∈ ws) (bb : b ∈ ws) (ne' : a.1 ≠ b.1)
      (allowed : Model.allowed u op) (ka kb : Bool) (pr : proper (bin op a.1 b.1))
      (fr : bin op a.1 b.1 ∉ ws.map Prod.fst)
      (test : quickDynamicPair u cap ws pools lookup a b op = true) :
      Impossible u T (cap-1) (childTwo (ws.map Prod.fst) a.1 b.1 op ka kb).toFinset := by
    rw [←binary_front nd aa bb ne']
    exact evalMove_sound pairs faith nd aa bb (fun eq => ne' (congrArg Prod.fst eq)) hc'
      (pv a aa b bb op allowed ka kb) (fun _ => lv _) pr fr (quickDynamicPair_at test ka kb)
  rcases quickDynamicBinary checks haW hbW ab with forward | backward
  · exact close a b op haW hbW ne allowed ka kb pro fresh (forward op allowed)
  · rw [childTwo_swap _ nd _ _ op allowed]
    have swapped := (flip_flip allowed).1
    exact close b a (flipOp op) hbW haW (Ne.symm ne) swapped kb ka
      (bin_flip allowed a.1 b.1 ▸ pro) (bin_flip allowed a.1 b.1 ▸ fresh) (backward _ swapped)

noncomputable def quickDynamicCheckWith (pools : Atlas → Nat → Nat → DynamicPools)
    (lookup : Atlas → Nat → List Sig → List (List Sig)) (g : Atlas) (k i : Nat) : Bool :=
  let ws := items g k i
  let vs := ws.map Prod.fst
  decide vs.Nodup && !vs.contains (target g) &&
    quickDynamicTest true k ws (pools g k i) (lookup g (k-1)) ws

def DynamicReady (pools : Atlas → Nat → Nat → DynamicPools)
    (g : Atlas) (r s : Fin 152 → Row) : Prop :=
  properPairs (target g) r s ∧ (∀ a ∈ first g, faithful r s a) ∧
    ∀ k i, i < count g k →
      ∀ a ∈ items g k i, ∀ b ∈ items g k i,
        ∀ op, Model.allowed true op → ∀ ka kb,
          ∀ p ∈ pools g k i op a b ka kb, ValidPool true (roots g) (target g) p

theorem quickDynamicCheckedWith {pools : Atlas → Nat → Nat → DynamicPools} {g : Atlas} {r s}
    {lookup : Atlas → Nat → List Sig → List (List Sig)}
    (sound : ∀ j, (∀ i < count g j, Impossible true (target g) j (vals g j i).toFinset) →
      ∀ x y, y ∈ lookup g j x → Impossible true (target g) j y.toFinset)
    (ready : DynamicReady pools g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, quickDynamicCheckWith pools lookup g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hi
    have h := good k (by omega) i hi
    simp only [quickDynamicCheckWith,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not] at h
    by_cases hk : k=0
    · subst k
      intro n cap run
      have : n=0 := by omega
      subst n
      have hm : target g ∈ (vals g 0 i).toFinset := run.1 ▸ Finset.mem_singleton_self _
      exact h.1.2 (List.mem_toFinset.mp hm)
    apply quickDynamicNode_sound (raw:=roots g) ready.1 _ h.1.1 h.1.2 _ _ h.2
    · intro a ha
      exact decode_faithful _ _ _ _ _ ready.2.1 _ ((selectLive_sub _ _).subset ha)
    · exact ready.2.2 k i hi
    · exact sound (k-1) (ih (k-1) (by omega) (fun l hl => good l (by omega)))

noncomputable def quickDynamicCheckRow (pools : Atlas → Nat → Nat → DynamicPools)
    (g : Atlas) (k i : Nat) : Bool := quickDynamicCheckWith pools directLookup g k i

theorem quickDynamicChecked {pools : Atlas → Nat → Nat → DynamicPools} {g : Atlas} {r s}
    (ready : DynamicReady pools g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, quickDynamicCheckRow pools g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset :=
  quickDynamicCheckedWith (fun _ closed _ _ h => directLookup_ok closed h) ready k good

noncomputable def sigmaDynamicCheckRow (pools : Atlas → Nat → Nat → DynamicPools)
    (g : Atlas) (k i : Nat) : Bool := quickDynamicCheckWith pools sigmaLookup g k i

theorem sigmaDynamicChecked {pools : Atlas → Nat → Nat → DynamicPools} {g : Atlas} {r s}
    (symmetric : autoOK (target g) sigmaSteps = true)
    (ready : DynamicReady pools g r s) (k : Nat)
    (good : ∀ l ≤ k, ∀ i < count g l, sigmaDynamicCheckRow pools g l i = true) :
    ∀ i < count g k, Impossible true (target g) k (vals g k i).toFinset :=
  quickDynamicCheckedWith (lookup:=sigmaLookup) (fun _ closed _ _ h => sigmaLookup_ok symmetric closed h) ready k good
def atlasPairs : Nat → Nat
  | 0 => 0xfefdfcfbfaf9f8f7f6f5f4f3f2f1f0edecebeae9e8e7e6e5e4e3e2e1e0dcdbdad9d8d7d6d5d4d3d2d1d0cbcac9c8c7c6c5c4c3c2c1c0bab9b8b7b6b5b4b3b2b1b0a9a8a7a6a5a4a3a2a1a0989796959493929190878685848382818076757473727170656463626160545352515043424140323130212010
  | _ => 0
def atlasStep (n d k parent code : Nat) : Nat :=
  let pm := parent >>> (10*d)
  let live := (List.range (n+d)).filter (Nat.testBit pm)
  let fc := if live.length ≤ k then 4 else if live.length = k+1 then 3 else 1
  let pair := packedAt atlasPairs (8*(code/fc/4)) 8
  let a := live.getD (pair % 16) 0
  let b := live.getD (pair / 16) 0
  let op := code/fc % 4
  let flags := code % fc
  let cm := pm - (if flags/2 = 1 then 0 else 2^a) - (if flags %2 = 1 then 0 else 2^b) + 2^(n+d)
  parent % 2^(10*d) + (a+16*b+256*op)*2^(10*d) + cm*2^(10*(d+1))
def repeated64 (word : Nat) : Sig := BitVec.ofNat 512 (word * 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001)
def atlasFirst (p q : Nat → Bits) (slot op left right : Nat) : List Decor :=
  let base := rawDecor 63 p q
  base.set slot (dbin op (base.getD left defaultDecor) (base.getD right defaultDecor))
def atlasLevel (md k : Nat) : Nat := md >>> (49*k)
def atlasCount (md k : Nat) : Nat := atlasLevel md k % 65536
def atlasStride (level : Nat) : Nat := (level >>> 32) % 128

def atlasRecordRec (words : Nat → Nat → Nat) (md top roots : Nat) (sym : Bool) : Nat → Nat → Nat
  | 0, _ => 2^roots-1
  | depth+1, i =>
    let k := top-(depth+1)
    let level := atlasLevel md k
    let stride := atlasStride level
    let width := stride - (if sym then 1 else 0)
    let parentWidth := (level >>> 39) % 32
    let packet := packedAt (words k) (i*stride) width
    atlasStep roots depth k
      (atlasRecordRec words md top roots sym depth (packet % 2^parentWidth))
      (packet >>> parentWidth)

def atlasRecords (words : Nat → Nat → Nat) (md top roots : Nat) (sym : Bool) (k i : Nat) : Nat :=
  if atlasCount md k == 0 then 0 else atlasRecordRec words md top roots sym (top-k) i

def atlasLocate (words : Nat → Nat → Nat) (md : Nat) (sym : Bool) (k h : Nat) : Nat :=
  let level := atlasLevel md k
  let n := atlasCount md k
  if n == 0 then 0 else
    let bucket := (level >>> 16) % 65536
    let stride := atlasStride level
    let width := (level >>> 44) % 32
    let slot := (h/bucket + packedAt (words k) (n*stride+(h%bucket)*width) width) % n
    2*slot + (if sym then packedAt (words k) (slot*stride+(stride-1)) 1 else 0)
def gbWords : Nat → Nat → Nat
  | 12, 0 => 0x0
  | 11, 0 => 0x20549170060647ef633d9a8c56bb718dd5e1b3180dd70f739be267311dfe77bf
  | 10, 0 => 0xb0024e25b0b22836045d0003d0aac00c04ca000e0ca00000f0002d041382a133785800fc080085ce8050180e0003010000d06d10080002170e401b7adcce00000180200080000615140080e000c000000d0e0000c01020346a170800414000180058100a830000303810047203106ea180a0102a8900340000a3000b12070006c0a07570000009000000001000026c04030600a0400bbb1205002bc1004c08d8021d0006024008500c0e4b8800800004bc6c02f90100000000200c23911e6a84a73c6e7425482eed41b48b91d641cd4599b266986aa3d0935b1a02756ce83811c736274533d16184bba1d6e2ed765ccc29526138d68506b389c668bed71868359cea3ee159ac63b4fe1a0cb8d4a8396946c6a03f98e76654d08cd8dc0f6206ea0dd911873a88f72c2ac5d8cc335ecf9cc23db4e3a26f69fe93d86ebb68f61bcb4fa83f291ed1ce437d2372d96a2eda6792cf091763ae3a52a7d19f4412d97188a37294308d6a3567f2d0613d8657ac2b511e486d02da32a11f439ee975a0cf15ce032cca504afa5661aec317c8bb21144a4d41f868188feca2d073ca2f298758bd62da863424c4429f5fd8e31976e32d681391aacf634ea45db0a1b1876afcc7bc2eb29d6a08da75b213454684682a54473b5a764c9c4110af2916dc2a565d8d36057249a5954d1a6dbea34d559d04352570c29a61ace321664b9c2851473a1d72d2847b4c735a0f642937d4ecb2da68b4cb47862f09f4fb7d11b501f50f71afd959d49f35663bac015992784de1a0d4398c7f5a75045e14fd94a44776c28c1bd0e7a18652ee231bab3519ea23c471bae7b09ec1cca25d8736d7e58ed13fb91a307ea1cd09d4e9f4654bb2d19322eb10574c98d19db462046eb9cb5fac2b5a944abc23daa7b75276a7d83fb54a2e176b8ed25a0e76a14b3acd75867fb196438e23db0711e552b2a461906f6235388eda5586f51be60fd811aa934176a88d171a0adb45619eed45953a553e551869d21265dbf634cc179a9361d748f8275aecb91c6ca7d68d08c31056d49a721a13aa57e10ad095024b2dcf3acdc5dc88324f68a4ca8d2c9359c6ad2997194737614c52a85198cfa99e623d4758edf65a614e819514cf81a6bca8c952abf71f51509c51d85352743a0cc15bb1a5294bacec75b48b54ff22b4a57b0c3404742bd541d8432c465aed017b4e770e71469047cb4bb19eb46895fd12bb215423d69d327b2c9e5acd145872a2674db7ca9ddadf58e66a0d05d9acb164c512d4932a334566c39c76586b32996daeca955927b5d73
  | 9, 0 => 0x5b50013f7b996dee981f73a88ca9f83e2f4bc4695dd2824b5a417d2873bd31ce7c4e60956189cd330e8395a147406e03c304b470d5f77938c468d223b47fa550d5281765c6adf39e955f5285941d575630b4d2362af8a3bd74a61e4d2d6d2878d4733a0b8feb630e966f86fb419da4b5da9717dc144142e4cff1cdf2c3559024ae353c5e867a54b1aac46542adaa62bd5293377a54a3da85a7ba00fb535d6ef4add3c50a08b95a35134a99a99da9037bed53ea4dbdbd3f73b837789ba2dc7b504e8f2e06701b7ca6b5516ebbce5f764e9a6d54cdaa121d7555aa78d530eca7c69f6abfeb6758711a2524cfe38db1da34d3a3d2348e6d214a78d77aa324d504692f759310a302268c2295eb52234a2ae96712ecc0b53c1aa26ed4cf3cef2a50253a8ef682b6d013bd4892a7737807daa2d719676abe2b383b4e8c9d3c6cb68a70474ea826fbd4e30524e233cdaeda60d56121f4fe9fccf91d6cf741a54489f538da1596a255f75b1ce3bcd5c9b4c4ed4e8de9f999d6cd3ad6243d24db1da350d37bf1477d55ddc350cc2255be2833d768554b8a7cf6b3cbaefa399667b2ca14a0ace87dac6d2374a353b5e880aa5d57a9f1c72b4a8ff99d79136ba34a7498634152ab3166d58123ddea5265b48ef14f825c5fd53138a3d24c1bb4d76852e8bb921c7535590441929024ff6942de87b49931b414ef566caafdb53c7a66161553dca7ad30a84bc3ea95f3adb461cd2d3962d42062b05cd167261330c3ac492b9355b3f71a747744a5c951f79a145d760e9833c31f7b48da351de9a71b95507dc4a4c2d49aff95197b81eb54b6dc963650c32a6ae1502a5d9cda409aa611c6a85e8d997b5e7b5e30cb51010b73dcadfb0e4d1fc2b125cb097abf1a40ebdea2ab5a54a89e34e0ed103c5042e396368bce294e21b37863fd97526992d11be337b573477c2229cd02cd199f348e34d4ea58e13ac1aa808c6aa0c544302062acc2a0cb2cd0f69319e26ef1c538dc2738abfe4c1734d8c99c1bb47c1262b4a9c4a5167447020508cea362d99d2641196daed197da6076a9ca142cc9a769511d0a4c9864d52dbc9d539583e5a686b7ecb935012619a25552ed5d933ec72809d6a0b2dc6d5364d32df69715570759cbd0a3df4d46a095f41a39262b53e231ce56a54bf8a7d9968ceaac03fcf9b47a2f4056a9f275bb0d318a7405b7c5549ccdb501e755226ceb49ae143317253dd2ace97ba73b6f2f48e5ea85b51ecbb66ad4b64ddbd4182d864176933b4ca56900faa578e62bacd6da550ae392976f55a9cf8d5768253e575b6d134a529f2687e974fb44b2cd4c52354a742e1cd503da156a3211e92a4e4f3fcc5aa165ff79caa7993569b4329a61b4a9e3b52f96a7eda74f5c98b498b51a2a2acc8da9a419e1d437bf696c5a9dca446d7a6eed49434eaea51c8828c88667
  | 9, 1 => 0xed8a65ed500d2ed4cd0b0c29ff340649b07b559aeb966d431b8da5921793a14962c2daa8249cab6a390e628d0d77418279a3063ee3528b7c51fd263d2f473e6812b560b9a5c24623eaa86cd0cd2f0fe54f0dea978d46b8aaef152f39c38c5242e33a7345e6f225b51b36a030e6606199571d493ba7b342692c51699514f7ba7571ca8329549d02989be81caaa0bd2d570c364cf86930439a7927372868cdaa2741b45867169463caea259d05b408d26d52eec2d3410f7532ad564ca62d52facaaeaf4e0e685abd0adb402a950d52cddbd4c527bc5cf7ded1db699d2dd99ad440b8c2bc30dd2b6f65e4c34e53cd395bc5cb0c8f30ed56f9fd628927403209bada4b3b497e140e5a91fa53051a56f3733e287585206838d0e72a619f0a51dd236f335119ed5d413d72f5dda75f6a82549cf0935a64635a4e592599d26019cedaed1254fc44731d2352fd1194c92eb1ac4e4cac38d9ac321ed366b68a0b7d21d54b71a078e724c2a945db768b33a4d8120a7e953b3bc9eef476c2aaf8fb5f8a57e14056d073bd1433a22f3497ea8fa69b673b19cbf873ac789dda94711b6804a0e62931c9686a5a60f38e1cda5edb47ae555fcaabb65c739835af4cabae9fcd1ff8a4091edd4ea7969b0f03af28108c986fd33756a32af4b66d28e39bee7f62714f56aaea8d47d3a5709b35a4de38d43f6a932203638c729359e83a926eef3ac5383a0fb4579875549a7e9d0b681b4896cd33e4693a252f31614c6cea38a54f6eb1aa044d5a2425db1b268d1855094ccf6fd6b867ca758946988cd1e8eb6f25543c696bdc422e3520f6609fd3c4b9d4d33d7140839d419dbbd1abe6d5735e9d0da453266aa35571cd5d93d3f1a73506e3a7c519dde55a2aa4f03c9a4fa5933b4a0507894e8267596b7ab8b71701cc9439cf9084ce57053ac6d91aed436f3694b43def45c691ab8dce3556967c50ad2a4b74c5410e7bc52e17246d274f30aba6fb192657e94c9e9aa4453d76807e5404ca81e93850e7760e6cdd88038fddaeba5a4d634a820608a3337bd071dd2aa7cd0614a5066e4c6aa5eda41d261029428d28d3cd49fb40f5a689c2b068d1a8c34635470a2c1365d1d3026e54c36286f41153b423f7986deac6a5dd127532354ae285a738b34aad5a672d2ea395852eb2e3549c3af08415fd553c2d4a3e2ac3bd34d1a04f4cf5da82c8d4f926b7ab0ad6d2799b9b0bbaba94baa0832bd3ff9a767698212e036960f626fb0d611ee4973bab5a656249de9abe9516d9a02b255442a7ade16126a6aa4bfd294a39a15aa1b2f48923e7e7fa007b671a68161afcc526b9830ec548b4e26c5208ebb55d6e646b05690176abd8967dcab029d5537a6a369213ac0469abf2a39086284a9688d3e1b474354995a89d9338313bb27502d299ac524b5a20e55655e89a75a733711e9e4cc9ac
  | 9, 2 => 0x805d6a4ed2265de272a946e4581cc5d6f931472eeb31baccb2d321adf1ba049c5e92d4fd9e8f71cf70149a748913526be2151dcfdde8d52d2632a342b88cce930c148453683a2cd321d8bc4b3fa9410560c1d329d62aca66356696bd551d3a3ff14c25800e38c470b575a76532deb71aa9aaa170d5db8c1975b58239f6948958aa7cd3c4822691f479fd9d8bda813179872bd52a549d4f0a7db6868668d8a51f744646943739c7841cfcbb4cb4c31c98337d8e37a47e4e8316d9d932d79a9c96755559c9cd1707f2524d8943d53a54473785114dda0c4eb1513b422b0cf5e28eca53109b80dcf4f08c95698ab8a2861523e8a7ac3141bc5d29705e2848399ff0abf29527ed0f3419e2dd2f1728eb7c32b51436a4f2152ada892cd4233a76b5459d5a2195528e71491e3032eaa65cae838e294473fdaf958696a76e4ee3529a4b541f4aaa2617061a5eda1108333f342bcaadf6eb97a626ef5835aa80399efb473286a91ce6a413097aa3af430ca836358bdb85b6057dd28a638befb45a7690ede958939c7b4a2de776ed132b93f9324e24d1946e0c409837ab66d48a8fe029bbd27b8b69517a06a4bd2951a6ee74ab629c48d534e76f2f4320bc95d30a0eb119bed9e98ef69a592639a4edee6889bd580e72d53f83ed19abd0394a3d9ef5bcaa5ebd4748a9fe947aa2d9da503d9ab3927732294f6f8d5584e28a83ed1f34f814d34665ee3a7cfe81948d3bab556546ed5bd4225f17b04d8ce99f9357e81c4e5582469c5409d3a639ac564e28d5cd16c7113654996195acd00f272675d48ea91245bbf7a4b984f8bcd00c33817a731c66d4aa4365e27624d9a76162ab4930ab5a6453e9042aead5305b4572aeb746a8c01c054b7a9cf84ed2debd2fae72e23f0639c04b51a1aa23a6ee92edf6da34b2aab73474a2da2934a0fbbb2557fe6a5369ce2eb7cd266737eaf411cc738b4bf01a05d839a5d38bae35624ea6749ab32b21ad4694a8efdc4c7aa352a828d8b0bc30b9aa94368e76182147d82d2b17351b46a1ab54aacbb53157ee69a273daad30c985813ac15656257a0bb35894ec46ad3830a19a6779b9dcd9386b2a256f5455a9f9cbccf0275a54afeaa1a8d28f9abe670864adeb73932236737308ed044da4e5b4a92d4dc4ede839cf52a801c63e4a86281ba77a275662951dbcd33333f266f45cd2960455fceb95dd6576d0336fcbf4c672c58642a7f690cd2694af6592cd0341c6d1a8def41952a5b1fe1ee3215a6d293d9c11c74d23c29e5220dbada4fc8b92196afb9ef30de1f6a8edc69f51ee95fd858657ed510d095571db19a09b4d7fb7e868d20b6a715ef76499b2a52a2d3a97493fb9dded3255b43999eddd8a7b75d7b8a78b6025589753de1f6a08d26594eaf8959cd2a16a95169ec133db372469a34f049a79cd472937c986deb7ecebd4
  | 9, 3 => 0xe1c52de7c32e326141a6a9ce80cda3b08fb564c9a468f03dbb37a7224cb847d19953ef625ca5703ca82e930414aa0af4af4bdde955358664214ece6ae6da3c36a227148fe9920d309137bce6ee3a04508fbbf424a8827a92d9dcd2d1264cf0c2d30deb9915ec3a370c2b66a35de6169f6f654b54a9f338d4b7a29d66cd3ac7d6fd3e9f65a6025344176f9486b3aad56147ed5a54e0713fb0d3fc9809218bc8a26e345c1ee62cd3a36aaeaf4aac8ebdbd4b6eb68f0d7c3ae4ca54a38a18734d3e28fbd31fc4378a46ef27ef941382830be057a3ad00b9449aa52e74330cc5f41ad77a3cab53a66990c35fdb407755615298c932b51a3ed02771090a812db26851c6f75a890695bdb4299ce23a7c98614c6eb69114c2429bb9d3e5b4b92153e3add3cd3518a702156fb0d77b5206cbb02b5101c6cf75c693a73f0d82dea2e85a0d2683e5562b2a34a55188faaaf523ed29425a056a09734e768aa8a11365367755524e9518d0370a173686bc9a2675c912660e35474aa539324b6a9636b836687459aa16a9bd872c422eb59cae5f3a8f789d0c6b40ca57a0c2f45730861cd966812df704de1a1aa506d7a56e15626d0076ea391abf6c4b1e2a34d31e90774a1541bad097590b37a7b6aa3ed158934beeb0af552c55e9c5dbb38a0bd076a5eac4952b6eb4fb68faa0e69da22baa68f6830408da21c356ab818589ca866a3ddcbb50674a33adf6a009727405270ada926614697a952f4a8baea517cc53a15e5e52b7416923974a571ce0ac9ef389b8ce3bd2276a5e956da4b4d34ce54034a98c7998926b9b34acbadc74d99eeb3a216e96aa28a188ceb8376893c981d931aa9f5c1a6dee18c35fad9aa5e6a4c56d2f8bd54172b2204363add6a50634f11dc73d56610758990a8b2542039e5675abb2b3713ed844a99da1a90a4bf15434692511825269c526238ef0fd54f92a3d76882669f3c557f4f5da94e5de1e8cd60ccb9235517ed1e2b5526936971405ed0826fa319aa0e568352902cd05ceb66a5778eaa83da48baa3a64cf9d2acb978d56a23734d520c9a71c187304a34fb30cb369dedb48f8362f3ed008d5beb391d66afbae8e8d09a8362276804fc47a525a7b4f1762cce96ada38b9a0e886ce9f6a4933b33b366864c0be7c758e78a07e861c4a97e71b779a4f24c48c998669da9b4205874fe289c933d4736225e80b74b385bd5b40c734a3c9b108d05afba8a74ee24defc530edf6f53e354fdbc68b95863b09761669399547d6a3b186af6e12a95a034726754a8e6a79699dcd3a1ef4a7ca85195624d397ef51ce296bd55b11a7f9773455610598f17a088e2281cdf19355fbcb264ca3c4a10ac502ca9891afbbae4b955bad339a567138e499546643c3a948ee1843b54e29366a7459e28436185b54a5d3e1846dc6c558bb46e6f454d297c9c11b9a
  | 9, 4 => 0x6093c55d5b436768d1ca9053dae96a02234565644f950356a23e7e35a7d46855194abde664c6d40dd552ee31aef51bde92873c912721f34f4da85c67da92a39a54b85a90f8d0c12677486756298261c8d56701cee96d110ad3932b77d16f8b2e9f49c47aa93dee386a91d73c69b82b91ead4e8f1b381bb42e4fe3a4cdd3b101ceb7bed4c4ed2c541a5e83b036926ea9a4259d4838c0e27adaa9b859cd4851b150aea8eea787fb4aba142934c21a3dab7a2b0a6754aae7c95122f626d55f558aa6991e8aa5f5409628956fabe53c3b357134a04a55d54a7cb68165527f9d3a14aa197629ed062bd3d73fb519eaa3adbb73a12eb9caf470ed0c37390b6b031ef052ec789d395b45f52e67a4e7bbd17b27a8a8e71a0c6165d2d2346778b1d56360d9d4e31640787499c49d3367b1d3350ebceb6252151a308e741b4ecebd12b726fb5463d223e93225125b276ae4ea7acc4e873500e6f16a956d35d74a352340634c46bd255b409a54226d21b75c713a5d6d40f22e62da0bb1a61f155738e69935956a41368fbde9caa58696a1ce352c668afa524db43a52628d2a289d439b4106770a39e0d3d8b14783214035a979d304b8a656f5410ccea39ae873166d4c3b8d45950dce7575d60c4e8727597d6246b0c336d2fc953f91a8cd00cc4e9ab8d07bb4a6a557ced2a193ddae771a4c2be982ca50c56a7d270681cdd87bde6cb2e768c612e1a21d0c8bc4e4cf052c468d581aaaba94164fdd26fa6623621a6d8e684ec53fce7759cecd4de0ca55b2939c996dd4a84fab427262a3540b33eabcd4770a04235524ac478d58eebac368a34e858d53194a9f6f4004e85095de78a137142a4dd00d23ecb33edd6aa48c3fa50a94f832acca56d6e8550ed33ff68704e8bcd53d5449d0e7316d10d69a41bc6fa950ee286661c9073149c75434f108546d4383487015e9e9a562186b4e1533d65dcb54892ac1ed421e19e3da5b9b487dbebb45e0d934467d14368fc38c9a8d3956a84b69102ee5e738e786af8fafbed27dc36271a0ba9e8cd6a428d3459a67f540f3acc0bd165b452dcf5eed277bd33f4aabe9479acc32a552ee34829777668f1950154abfb44ba9c5a2d5043aa29a5f794e00fc303fa26c62f766a8319206326bf2b482a36a49d4997a4d69e624ae9e71c330a2524ca748d011799f2607f54aaea8f2da0208012275536194eda16473c4a8ef324e01954ef6ab630d621ed41954eb3371f555fb2ddea34067b9af0cc342989b5074dfc42712d08e2dbd0251a8771464a04f5698a126b7254d969859da3f52b44a342d4e84e258bd2abde2457ed1513999d7a359d6b033d187f87d7a8ce74c8e6941ab21cbbaaf2e59caa80c52b19a8527500ca9c01d9d6eb0f2009cb9dacadd390ab8a14f16d604d506f9a559d66d48dc68d4a92774a8e6e4eae44bc048f5567
  | 9, 5 => 0xda25e83a7b31576d0928d4424b7cf150fef2b307c056a1909743eaa1f40bef26aea4d0d32894a51532326126b6b9e73aab57aa4f31514cbdbc59d5d3a4be540ec6b038faeccb9a297066a9bbb94838e7f6552a1ed50018bceb26b54694a8c2d51e8f721f0c17eaa1dcd3bb4a380e63ccfebc71da82398da25edaa1c9d02d2a89a1459eaacf956218aa6a95604997f39af14a6166623b7c46aa0453a04ef4dc9f4589331a0fc3ca701c984fb50ab1a55a7e80d1ea271a711a13a9007554074197b7a0f2b4c21cb0e41ab7b5b89bea95eadea53772aabf691cc9af6bd5ffa63943f8726c5e45da94aa95a408a0e7cd54a7b455ee49b2ed5e933348256d673d37cfb41b952bbb35437e2b139db8d26805a64c4bd19a51450a57a06a945dc6b547d4a1241e2fce9cc75c3283a5d267f229c09c2e59aa724e73ccc388d5cadf66a74f86d00c7397e8ba791b891cd6dd344f72c2e775b699394db3bb4a0f680d5d69d3e9fcc36ea56e3a4c0bc31df8640f68c437c219312ae7065cf586aab58115eb339b0c244a94ea5067545c3557fe1855c558f9aa9334fb50ca5698dee3265a6356683d8d329375728f78a4d21b550d430fa5f5e529a2c55a4cb26a945e94c5e931e123312d4f4c4a63b50eb0aa85d77210c57b525d3a5c27516b7ebeda5779a1b1c61c529669fc1b135ded4458bd9c09e1f3a224f6f8e18f4da1192678d02a042a97852183f17a84361ec5ebcadc8d3d53eac1eccfc3595b49d7153f50ed59404d2644254f5ed1bac50493a7a7542a619b29dba54a935ff76ed112b52c8bb95a2eef49e0b6595d2f54ef4f8529996f83f0f292d4d5c9dde931f78aab635234a98bc34a9aa498e22c46863b51c071c4d06de9eb0fd5251236ba748e6d2e6c3191b456e746ca34eea12d90faf596bb1ec7871cced28dd054b649b1853d68355e564ccec99b5295126d64d4a6f2a9c521f7a85214ad34deabd39f3a7da849c56a1395223b4b0a56a661ac7da58347a7d27726d05a35e1d9a10966f5b7d8659c9283779a67d468178d26a437ced453b2e586fb63b4bad6734b4afdb534daa0ea2cfe1c4efdc2abb43ef152dacec2c330bb461a94d95aa75d50a2e70f506f8a7df289c196a5a2942966022da098e75836860c8eecb508b6a3cf0d1043dd2850679a5e37036ed13d8d41f3a046d542e4802c33eec3a9304fe62aca3c96db407a4c47c29cc738fb8a6cd276aed247d52434a87a340e24ef8da51ba6a5dbe6a46aff45972eb1ee74b7bec87d517b4aa3b0d4d47c39409ff7a86e4c05ce9a8845c59a5429ea9c8ef2ac13762128e31ab8c7fc3400e3a0906ce6d000c30236a6a254546d19f852b9263fa5460c692cc54a94f6f1d77ad2a674980d6a35ef4c44a8ad3faf0e730754e5d28e6da2c2df395be894aac773b474f0e71511da8f873a0326c123776e
  | 9, 6 => 0x701900200237904a00000000900400700700303c00000a00c14d01a02202f01c0140000090af0000cd39800200400d0090040040000030070640b201100300100c05e00000101400302200202b00601d00000a18b0050080143db3b42ff00406100a00000000784901f0060070005743620080c90020181e000000201101d05f0580000091c400000b00e01701b00001400300f0040040000080150ac0f9003033a350050007fc00403000703a00093f00300202500a00101301e00200701400503c09b00e0000000060112d400000600c8fe00604f02600200a0235d40060000a300202005103201e00100d00000400000400197400900c000002a2c00002000015601c00067b00007203100100c00100500e0030000030080000005ee00500240400700200300500800135c00100600007100001c00000200001009f00a0030230310000000005e123e00100201b1e600402d02701100301b00f0002914ee01b0000050004fe00005f01400100500400100b00101100800100900106f00200000101068489603401b02a0070390540000000480030010000160050055a600200104200403900a00000000201000004a02a04b0040023d00070052d600800201800000100200000100400201803301200000700100e02700201678c02b02a8c30030030330050040080e701907d00505d00000103893b00900100000000000100000104d0100070010099970009ae02200502d04800901202d00201200201200200200500200000900000274e552005414a9400300903e00d00167101400500ea2102e01300078761b00aa46000000000000011053000000007122ea94fd32bd1b77914ad1350ad52838a86a747bb484f41c92234bdc74fbfcc4a4617263bd023639ef5c52b5b48bde61fc98c1d5207864830d754ca118d5534a55b6848c69fd2799ee71eaf47d34efec540282a31d62c5e9259fde57a3e2152fa4c6b93d6ce314ce6ce38c799194ad30b24d43de889892abb9c1a10195640740adf0a39e5f5b10cfbc5225b49be5507b4a38b44e87b3ab0c4a6d24f4be1d269534553d290c11aeaeb1fb0d57de80745966936774d2cb2dac93259b434abcc549deb4fb34e3aa9d7342cd8c954fd4a579a66aa4e0575a89aa2dcf6294984471e134a4a07e75b451d41542eb755276752cba71b78e31b266de528e91dc069f775a74bd2a08a38e2e3a5f547b6d05941973b48d70c2846a7ead4a38a6424f74669ccbd4fc033a9d78944c394de1e9fa7af40bde84f9d5a67a80f55112cdbab545d4a949c6b64aa7073bdfb44a6151c38c04d10059a7c01e754cd01a548d1a546d5721ee56932d06b80a5478529ebc50b9262da54f8d6aac8d17b5a24f1567de8f1bd229b43e70c055e827d55ed4bbc2909bb7e7045b7b4a3fec458568c3d51ff3719b34904a857
  | 9, 7 => 0xa280340000110312b300f00003f01301301700c01501503d03304904e05003e3b90685d202500800e00100000a00000805b0360040080000000010017fd3021f905808a0471ca0507fd1a12a602703500200412000100848101d1dba5b04a02f3c55270020d328504f05c54c92a2ae0bf5e800311600707500801f011a880b048c8900031780001270004cf00a00100210b00000c04200203304400204629d0fa10e03900f0000290000030195ee02f02b4ef00202205e354023080779032ac705152900201c0120b000a00100a0006240e20000800bd0720b817e11500002c0010015171f70ae00100a0b582707a0060280340950281c539d0c10cd01900600f01d00100403d00001b00e0a900500200009a00000009900f01c00b0e22db03709a01f79e00000606800003a00001b02900500a00200601a08401a185000a6500000300225492954204300505719400001506023600002000d06e07e02d00617f0001bc0220070008cd00a0000000000de04d007a4f0830e900601207b000004084000034a440240128c00000150131743f70140960000d20019ce01214191686d001004a8200005a0009990000832790bb0020100000cf0db00b00314b0069a800200c04d00e05206f10d02800000f0ac00000002900e03e0157c500169f05901500602f00d0000ba00001200000b1bc0000940650be3851a803f0f118400b01f01402100e01901302c02928609f0850279fb1210039f502700600c01005f00103400d24600700101000000605001600600200000601808400f01f00b04d30503f0380190080151b000600104d4bc98f01c3f40bf01100500710401d0060000040490000186c400f00101501d0001e7000a4303803401200803e0050e301d00103803d00201300d5200040208d300500300300303800700d02f00206a7ce0150cd02d00d0063f95b401000400004400302d00c0005ba0400c100002256a00400601404000f0183cd0030a60100020040000030020000000010010010020000010020000080002fe02004700000250b00081100d00206c00901a00000c01002300309501d00d01b02404200600080800700700
  | 8, 0 => 0x9766d9bd282d5d0cbc4e01d76f107f7811e6f120f7896fed228378146de0cf79131a6d1a3e5f9c7d1e32f024825e67193fa5bd1de29a738c62934cea904ca8d379b9226f1bcf2a64fca8d7bbcab73d976d08a8667a585b472ad3e347b4536ed1a2f5e79e6d0d890221e4696b59b79266e01db454a4a94c544632449cdd2a4984a9d893a7a2ed2275780213d9925a460ded1c1f7896c6c0ddf4aac466eaad5818e6d23992f285d1d781b465b4a1fbc400836e1def9b04ac3cbc9021ec5682bb48679ed0f00da5536f0eaadb204490b97b40f7d1cf6bb4031684f09bc71ad28010bf3a16f24798a478ef02039a96c511a959b49eed11fc4d915ed15611390dba916ece02fcaa27da704aca85c92a9d26d28d5b47fe69c19dbc0bb6d05d55683cd89ff1621e8b2ce87a749bda1665bc6c8d49785bc528ed1427b44ad52a63f47ac1ed09b7689feef196bb413aed101bb46964e96412625cd1cba7054e340e54bb42f4ef1f89b4334ed0a9f68a094a96d942674c61f87721aa5f271bb458a6d1089b0376cea38d477ad4083b73b51666de05a727f4d54632a8c2ef1514ea1eaed1b4d872ed528dbdb43fde4a68fb83d54a88ff7855466d143240c6da032533a5bda0687b46cfe906959b042d28049bc6e0102455b45f56d193db8200ed18ab7a7af6d0be9473d15110f9183d76d209d284f9c4a3bb47589d809d5b41bcc95e477072ced1c753aa58400399525d3e9e32f471c264978512403b6cf47ad22dbbce8578a9ec9585fb45cbb6a6c7b485a6f18e14709d6d195fb4145480531180c0cc80a1b4756c60443b46aeed27cb5422651d588f87e8391d71120e0da21c7bc3d751ccd51290de78e934c629badabb728a5d1270bb460352946342ab26d1ab79b3b2d5147db408dbf8fd6dd4ab4c974f888e15315a13c03dda06e5b45ccc8e344dd7dce21d694a33bc0a869b4730ca14a94968469e673280bced0841b49775e05950a471d3d833bc77e4b261179330ef06f92a216ca2a25b4a63415b33a793c63a7c79b34c69eaa31a8fbed1aada796e669dddb494f6d0fe3232f1ed07fdb418fcea8b99ba10ed089d1a5a5d6a057bc4eaef0161b88aced0814ea515d1d4d5688caed267f3485c66d797b481254dc0568a03408055bc5bbc49cb578390c9819d3a36fda1a351288b6d24d30a1604960e325614d302ccca52cc4a0e71231569e587443cec4aae76274752ca15b46e83688c947540528f9f9b8a4618dd04f80f610e577a5b36c0cdd0832551d861623fcc28be7a17adef1bd3b843ac08ac1685bc4cdb7d4701fed083d4c78fe9ca984a9186f0d17881b95e5c0724634d68ad102315e92a3d9b3306d05c2fc198c61e8934837ef0f6f72058548827344e1ca8df69317f510033478d3535d53bc19e6f05f13e206b6cb81b45f86204979b436e9c23fbc70c
  | 8, 1 => 0x897edca0194421c52a739626c151072f4798351d26d548e6d1c1a1b44c851d5efb48fae90599aaa86ed2a69476b2ef2ad31aa5ad2995778826d88be1b40db4fcaeee211b5291d547539c42acbb49c36d086fb49a66d06e1b4a6d6d1045b45ac6f09bfa75bd4caaa1b4423b8aaf18a1a86d29c79a852ed115fb8a725100cba1401d30ee5ad206e929af728026e26a3125ec48df4db426c6d2ae8f83b251105aca3eb6e09b79b355ce89776a682e9e9694787ad1c2c3bc8e26d050b9400ac914d99ba47ea9e21027d562a4538a38aed1e8f600256f0b3b7a4dbd30e4d8a756d1d464ea716ed258d47a5dc09cdf24537d1e80b1f38e6d1d430870de91389a757b6d2959841b96d187db404fed20bd47701ed078578a944cc3756805f4d0f23688e5690b16c61f44a9b211a53fb7ce85a88ca4ea56da76ff51eaa15a158e78611b496a4693e3289456d1a1d278fdcd140e5397551c6453f0dd421949bc78eed29219b874e2a8652a255d1d0d9bc0a25e0060f87894907e9024f06d1e3533115d1d58db409b6d0147681b0d1c90b28235ee1eb0aa515d1da17b416a6d270b478e44be347449dd56a445a122d6f00d74d4ced690b77856fde152da1263ed19e9687f5c90f14ec31661882b471c85293d9686bcee18fd5a9d4e6dba9a400a5e16c5b4938d293eb280cab80941bc8a54f0587a74aade19cfb4157cea8da7a19b5327f368246d1d86ba7665ed1cd5bc4aced11cfb48e5c95319b42645518d9b4940ed1ca3b54bd97e5d5b498d5aa629b474966df77b4a0fd11e6ba792620c925b86b5d890aba715de9d8eb3432bd88669471836d057b529276d11959b0566907f93a722d586e70a2c1ee0f3ce4677e6e289b430b5521cdb426e4a909fbc8b6d1e9ea42a98ea2171706d6ed104db80e7c09a899b063e293472c9ad509f5b1279f4ea6a7b4044b6dba98a8e6610ec3b434d6e1f0faa5a86d0ca1b8258c98b45b4ac2ef018956296d1ce3f12a29ed20fee753669e0599b97f5e06b7b425856014f4736166d40f269534a86fbb486fbd8d55b49db6220ddb4155ef1f872c7a6b763319b0ff6d13fd684004d05c5b87d65a09b6fc118e6d5d5b098bc9167702365ee14191272b66df738a2c854d143b47f04ec3778a19b6e2200c33a1e2136f786136c0901b42a3d1c3fd128876f0337b4919bac9d5181f958a15bb459d5c277c333e05287df24893c48b5f2a0f0391f3f1238eb90abfb477c69241744062e78069685c7ed0cb1b46f8ed212cfba8e4b24019a6164b2115b438169d4519b1d74e88e9b44e43aa06772304cd018fb8086caa0adb43d5d29b5f8a8dcc91c2f620cc5a1cd3bc0ac6d0179b4527d31a5db03ba6d2a954a2d2d69855323efd1c49b689a86f274d344edc095a91c463ed14d192448ed2133bc61e4aa38bb4870ef1299605fac09d81477
  | 8, 2 => 0x6ca429d1c0e747614d29efb2870966c861785c2cca96954ac2ca038bbc8645ca127620b35307559b99ded1a9bb49ac51c3752a344d361996a3a55129d74a6bd24ca319b3ef44846b443caef06312b5a7b8271bb43695a19fdb896c4eaaa953797500c7b79250da2993bc4f8ef26a5126dfca9c34f82a0ee156b686c3d11337127a7981c073b5759019f5bc64ccc2245275a7e9dfd9b41a9d6a30d542c85211833a25369e9a36869ad1ce0b4099d510626f70895f1319bc1abc980ab34166e6c1779e7cf69c731b47d44e85a9001dfe189ffb03d2ef025f9a010ed2a594a3514081c9b43f45e105db41bf5e2741bc40e5a80cfb48846d0a0b2a35c6d1dcbb413dde5fddb40b13b26c1189d146050ee0791ca905db45b6c481f7b4090ef26fd259c669c8614a291c61ddbb44726d0aa33a346ed1fb19b2e9ed01c5128ab381501ad3c7e6d243b4451e6c3454360c3aa06b473e6d1c1f38a7f2ce81459b6f1ce94db2aa56580ddfbc8aeef01956892c61936508600c921cf9b7b1c48de194a514e9cdb2a6556d294d425436911f9b45c166d8f73a0bc5a9ae1b46345298c3b42bdc21896da0f2d1c943a71cfe9e3871205c6d1c9b432856780bda765ece94dcc63e0ed2a1712586b29a6d4780ccaa599bc4644dc375478386d2917b417290d456da3eeed17cdb40f44e9d5db864b6d0549b40104e96b55e20969d37fbc2fedc00dd797976c25f5b43596d13b1b47bf6f0a0d781d65e0a77b427b5a269db4446d1e675477913820f34793c535ec968215e6e9d178041691347913f76d110fb828449a95fb468d40a03d3a8da5e090f1213366c4edb4594c480236219fcf15c293373e69f5c60797ee03bdb406e409447b486a6d2887b49146f02f0f7a8e6d0bdd246c3e9d782eb3a15322311cac9e6cab10f952d1d5c7bc2d069de29a75e34e86fb2e9b0cf23ffb42076f1571bc5a54e8267a71835a058fa46ebef21b547aa166dc056822dd295ffb48f651c4b8f83da51e55db4acb6920b5688096f0a2b240fde6d5cee73a16d00fdb4486de0b73b480eef24bf8a7eb5ea202db3a16d1ad7470a9be0c6b44a33c91e818f797ef12e1471d7628829b86f7ed14bb3a858529197b85c1d2976bb41c5e22857b436bce852177755b4ce87459136f2a29108d852666b086444e9225b40d26d207fb4786ed18a3bc5c9ec1cb1b48d4ed22b5bc399ed179fb42b9c0c932dd8446f149f4a5bac92825b05ab66c23fbc856d1ceb1bc982ed1a0544418ef22295458c5a05639b8dfde04dd9b287d1e39d9b7e8534ec9784e8629b79a72d6de9dd556272628349b47c75a01f9b436eed19d99e67769175d245e7e6d0c7b4897620f2147555c0964fb464b6d144b1338ed1cc919b9ca6d1f0b9ba5a4a01d5b48435a24dcaa0fa52802db40b5c69d67bc9456d0d1f47948d1cfc72
  | 8, 3 => 0x2574729eadce84b00833b19a7788bfd28338f6491ca0a0f541b9ed14cf3a6b04b1db9a4606c98b53bc502cca28b3a35c1ea03fb4970ee1a35473675e9569b4270678abfbc6a5c20166606b252c37570848ca1ae4da13f5e12dfb49cd6d24b59b12bd1d8bba7691520f631a60cd81e77028104ea8a0f60c451d486ea39e6d258bb49abed1377622ace9e9d1780fdcea2137a226ef09679b53a6d1643a18725896af9b9796d1b674705ad1e01f9a55a6796eb409014b88ed9b0036d007ba706c4c978f2e8deed0f29128d5ee1d13bc38058a515623ff3291b8431f43498159a43a51063f3a850536a1b027a16f28e53a18b66c941421b34092c5607bbed05597a1c3d49c62f87bae9c4219b1f15e190f47295ef1815243696e1525b49c966e0f3b4729570819bc1f9cb05ad680ae6d26a3780f666de2b240136f13d11210eed0ef7485256a069d568f0d1dcedb40ce40a8a54717bed1db58a11f5603e3b4641e4a4a1bc81bc90a9d2c777ed1973a73e6490d025fa49ed037a8f0d45a97f9563e5ceaa6db4338e20269441766900a72a675529875475aa679d7042915de2590ea5676180619b823e6cc6bbc63566d31b9e5da51154d9ba9d5a226db47aec90f03085ad61a8952f59cbaa511508d840a2ed9b2293d971493360eb498d430825e0897b49c1529bf5bc55b66cadb3a73e4710bf785ca520f7f4787eef09078a4e866e0319b8e8e9e2892a47c136461b496bef1e71180fc514c859baa861a6913a369b6e7299b4c512a243283206d0321b848fc9286db49edcaa073bc947e6d76f242a8ef1f6947087b5ce85440a4ee1341b815466e6bb2a6c26d03437038b69e08fb4758aa87d3b46e1ef050f402893e1ec7472cfe6c73d1a6f33fd67127064bf0fd5b899ec483055c4c06d11715e855ce9e83a485cca16111814d49ca16f639a6f2b29789216d0f75b4349e6ccabbc45969e12b9b0c4d1e2364052cd1d24314084a0c8c78a7c651d5f7285fa3d1faf9a5bcde224d86137ed1363a75c566ca3db854b69c95f244435a048f449375e5319b4722d1cdfd4700ede28edb85a0ed00b91865567a7d4f899d67891d584d0bacea1b43606d19b7027fd1342f78a578baa75f2a6095a158318864de2a8d124826d23d747236b29491b4850ef1a55682becee91fb49e25a254242890511e318a4326f19499b1c2ee037fb46865a15693a920de157f9b01ced20ed2a25ced1f914a1276d17d15a53ee2a5bf475cd4fc4559a8e63e1ecb4c98a490fe7a75db6f13ebbc44f38820f261eeca018add453ef2a713a1f9a4d5632422f4aa94b5c83e6b517b476886e0e952824b62a8959b7804c9db97086ec908419ba605e9745430dd4611674a9166d0f313a5846f21395a8f066cb7792aa251ca2f4c4d34c8685b49b96d1dbcaa80f6d24c7246685e00f9252964a8b2
  | 8, 4 => 0x235f8813762a485b4281d1e7ddb48a95a0541bc8a86d18c34731ad1ce33448dbdc1f493a207d1ca010a333ee09e5720956d13f3bc3f6c10ebb1a68e6f06359a53e511d47bc935c9909f4a1e0eb02cdb424d4607db86789d1e29fb858ed010bb10aaf64934bb44e651d4ad6a9c46f1c0db89c4d88429b84516f19f3248c3ed139f28a0c6d0ce5b435a102463bc79b6f19e093892ed13952a14dd1e7191262fed1f979b3e6ef26394a184ed0f8f4aa39349e01a71115594054756ca3cf8112980d280bcc4698d1e069477556d1e81bc2ea28a24b5b0866f10a9b848e6d21e1a74fe68681f026e6e10f23b405446ca15b80de4a2479b409262cbb73a0ecb68c04936c8ed05d99467a6f29639b257ca91edb4561eb65a7b43416786c90204d5582b968911468465b07bbed155d3a15e6f12fb2a821491a2fbc0d9ef061bb46bf69083b325dbee1f5f47a736e2395917ba106457bc4c4de21675e45e49438bb8107691d05b49b64a12ada494a56a57faa10fe79da147491d1de279b48dd1e0c4f8a866d04c7025594ecdd1883166d0b214a6526d0789b4214bad4d3b407b6e0735148cadea9cb47667468f8bbc235ed04737890951e17c738926a020f4c94bde218093439e9c5ef9b2015683d7b406a66e54eea9b8ce14ab2c2fdd1015db89db5caaef40891ed128f471d44691c5b46dd5e0027bc655e6d5b3a77e7caaa0db41102890e58a6da66cde7a7a616d1721b814e51009b68171ed103f4709aacce84e24d5ca93d1b466e10594f783724e94d134a6451d510e2892b68b0db4a76ed014b47a7466ca27b86b851e3df684346d27dbbc41669cc52eaaa951d689b49efee067546006ed29e3b41b4e9d237682e16e2423b43e16f0975bc73669e943474106f09d50a7f4ee0bdf2a398ce93e1a449def1149183e8ed16d77889466d9a52c7b26f13d9b48526f14c7785a0da1a9f8f701c927059a92966ce51b41ed6d0bb50a759ed10a1b497b4e83dcec23be1a5bd4722c529168ea9186e1c213a95ced2a414a3d3ce8417b408169c6c99212466dd4fb46d2ca1fb6eb536ca0095a8166d8a018830fae906014a22212a455b4717ed16f32842a3299f7020085e0d01b423f5125d94f0826d21753a4f9301769789654ac1933407e6d1983bc29ac0a601489b42e933f785d847144d47330d1cfbdb45425aa7f7b4077ef062372288b6815cce75c641d0d2f8d5421b22de8166f06bd47213a0cf833a5c9518a73bc54f42929768997d1c1251f90dcd28ef68668e852458647866ceb145a49ed10574739ac00361b4a4ced143d08498ee04e7474c65a971b3c262de2577ad4b56d12a53a88a5e1d9f9b501da1591b4331ee014d28a0dd015fdb48ce53caef628cc511779b490cd1e386f6468ed1eaf62802528d6bb40e96f14a8d403252a021b49c85e1e2f475746a5
  | 8, 5 => 0x64ca9419b51604cf83b81d969d6b944283d32a06ca462d1e9691a26aed17fb086f3c49d03024696f26f53a7a86d0c31b40f0c6256d321b24a1f2954756ef16137a5ffce94a1bc67047e4cc334eb369107b442097cf818a9a4d1c06fb48c8d812e34728951da45b4351de9eb13a81f66c0b34a2af6f16fb9e8a1ba81a12806555a447b01dfca23314c4bfed08e3bc62566e0596289c488fd7082ea6d0fcfa78f7ed0433b41f75a0598f83f7ed05d19e98f5e0ca72b285528517688c350eae59b574de97fbb46d766ca8346829eaaa8d3a651ed2b195285552263568468ed22799b75550e345b8543de1c2db418b3a8bcd687656d23d3b4537b327a544245ef03a3bc6b46d28cd3a5e751cfa8f0961c8e3573a24d66e0694f2f145174bbc2edef2af7b429fce89932a13ace20d8f87dd6913cd022f2cc94fb473f76d2935b47ffd28fe13a3736918a5b47d790e24ba79585e4a592855bdc8a69422982ece870876246991326899d1de134caa0b988473c2b220d85d475ea5606e5b8aa3408c0dbc0a86226c3474315149dd88063ef2a69b477f4929d92879c51e77bbc7efed07a7792e96e2545bc6b04960f1b4094ed28c2de953ed1661b417fef1eedb8372d8a8353a34fc6295f281afef074eaa08cee21499b25bed06b30a24ceb42abaaa4d6d10299b2725689210c5c463a9ef02579e9e39f7a1036e18c6f4468ef07dbbc978d1e6dd1a1dec2a84d9b2961c1fc1b443052192947a82da0bf19b236d1e9c3b47d9e9da4d8a1126d16cb882804682e5684f7619f1b58aafcd2773b43224b14fb479956d27cc1b3e0ed00056a5ffd8a1b72407bed01239b93c525c6d3795ced2689bca366b1ff1b44954aa029b4692428dc1427df54de299b126549e784380f981853145d051e0f1b4773d1ca83bc3206d1231a7521e2d2f5b4a0451d9bfb43d3ca8ba9bc89c4085294773a4a0a5bb463940cbcb8a3f5d2989db4a1958a46bbc4dc5a1bddbc2d9a0c352e33a1c927e3bc0c3de2affb442bed23cd2a456c694a502187ee058fb4530d1ce1b9b3dac497bbb44fdc0a3c7b46c6cd1be57a1ffca9ccd2570166c4092b8fded1433a73f1ed26839b3fb5a2999a452ced28f3bc600ed17b7b89296d28afbc31966cdd126456be2404fb946ce86fd6076bbb2655a77c0d0d937b49716f1b59b810d1c80287a00a66e015b436d6d287d477936d2785b45f96d0d754a44aed0e0cf83edea28254a005ed14b5926c16d1beb4707f5a0737bc8985a988ba7761d8937142704d1dda6496535116313c25666de5fbc7096d28b9b44ba381f72d41ca66cb19b46a3da1be5789dc560a132c8663b0b359b0606f13e4d3655c499673c9aaef01d702645c906d3b4862d2a7d56816c6d65acc09e9ee1b6cca915ed16554a7ab6d087d7297d4e801dbc6be5115f3bca84e9cdb13a84d9
  | 8, 6 => 0x15cc213e2f73c1e2853d441905583d7b4a002a93af23285ef0c974778069c183b482bef13c96a0f8c48f739b2d66f17ebb42e4b2a26bbc0661011b9121bd4c881bbc1baec06a9785825a9dd5aa866ee0855b475f9042f74a04444a6d59b5396d033d9b8f7468ccd9b41252a381445e853c37483a983c95fd5819d49047bbca0ced0525b47cc6d13eb47a1569ce91864abca9aa162a89ee1b57445643a80cbbc0c0409935477ddd1233d8789f5c1df9b4523ed0acf288446d031724722ef07d56894e51c0c3268e76f1d894aa6549a3e5473136f2135b45e490d33db41ee40a64d3a88ec4a869586166e05099b2765c9e17a72aced170f6885ce680a178478e6dc9d025ee66d715a1206ce9abbb44b6d118cd8689f6d068dbc95bed1c7ba785fef2009a4612ed234112479ed08bdb49206f25794a59b6f191328a27690e472646bef1c57bca80d69db9b43a76d073762739b81319b466c4d0703478e8e219a79b57a6d2160f86fb6f28a30f24ced07393c3cbe62ab5b41635c9011bc21dccaa8b3a40def0e754c2525a9dedb54bae6e5b9a745049514d9a9db5e20df47a933899e4ea813ca08a38a9eced1987b46426d29d7bc93ad3ca1547a10ee00cf3a33262aae3629734928c0ea713d1cd99470adb6a9abb88913e13673b8b5491845b4222d8a23b4781d649d0d6428f3cd671b40a537d95568435ed11019b7f76d0319026246e198f2a17f6d07688049cdc17f732124d1424d6854750caedbc556e18f219b7f6449f4d3a17f3a90c7bca316d286d685f4e860f8ea4b44609bfbc31269232b28556d1e0594a21a6d004fb48f266c8ecc680f3a9c7dbc2336f0d8fbc4fbe6c575bc29b6f04415a3e5685b513a600181f75a46546d15312a51a51d41d568a4d1c00db401944a29bb43d42c90e5b460ae2a7734728fed0b09b4a26de9a6d540d24e9ae9b84356909cf9b8426c1155bc74dcec3c791289d8a5f347267d10e7f472c6d51a6fb4318ea8ec84d9d76d1a33b46f53b0e71587a64484d3bc602ee18599b1c0ec11f56831cc506e79b129ed25d1bc3576e10bb284b83a9099723ff6d0651b41d2d310fd9b3164e8b437297cb687bd68263ee13f7b47145207f1a700366e71bb473136c70bb0abb6c1930da2e24ccaeda8abce9c109bc6215027797a8dc588c66408b2510a19841376d278118259ca2263473a2ed03bbb43b15a22051249fe6d92547117645f772e788da0d2f783c85a22b178663e6d6ab1224467a7a7a7448ca8b53b45a3b4d7d3bc4556d045b4465cd1ca159484cc99b0b2426c6d27d1783ae58aa33126246b468778ab8ed08739b618d1cb77a7087c8d673a493ded13a556158c91abba044cef295fb42ca10a4639b671d14a33bc3e8bac334f26bd65232bbc56669d0cdb48ea6d219d5697fe9d5031a15def03f18483744a4ccf794
  | 8, 7 => 0xea2066527daf95976d0ea1421c6e2a5284082cca8d0b4f64d51db715c1a16f038d8237cc49447b4a146d0df5b40ef51ce4b3a5a566c2607a15c51ccb9b425fca83439b5e06d147bb41db4e99e1b85bcd21357b46e36d0887789eb4aa2670a3e24e8440f6671e68435b474e51c071926016f195b441ca6e15212614d3dd7ad3a415ea9ecb12559ef1a7b42951da0917343ac691518aa4cf6f1bf13a32558aa73bc0166f2439251d751d353b46e04606fb3480ced1c45bc4046f0ee9b443eee17c78a9bc66d6f54702c66c4478fa5a66d485b459ae6cf454a0404ee5732a7cd4e8d8f4a73f51dbed781a73d565f24867c8aabfbc121ca0621bc8b06190c99b9586d28d1a73a26b60f9b45063a83e96a1c3d1ce6d5a3506f28364068a51ca5b477ba5ba3dd9b07f6d12515a8205686e73a2c2b8c2fbb85f4ef078fa41a453eae79b1926d070d943bb6c290bb49d55a1abdb4255ed1527472cdee05b1b4666ef275a9335ce9e72bb84bce6d13b78033c94943b45f2bd105da490b1ca03f47448ca6a61287016d18b3bca6fbe0a275a3ec4c800f1a8d65806c47238a51e2d7bc6516d2372fa9f14e9a2f8b89f6f0097a4ac3ee1a0944237e9e6172a3cace9b233b6186d161554776ed03eda465fed160da443fd4c21fb45a0be20c7b494c51e6cd2a7ebef1ae9027cecc978547287d1e6bd8aaa0ee0152b011b5a0b954a971e45ec79b65e69e6b8ea68a6e4219a47b366e6cdb8610ed17bdaa5484924d14430ded08e9184f4e6cb80f6229c628e72a65c3b15ed24194d8903bb44afe952556875166e6c0da0236f2349a7046da08a99b108d2a7a568348b2a8399b5cded08d1563efcea747b40e5ec0398f838fc2c377bc23ced1c4b4743c94cf834734aed0279bc1dd6f168dbc620d11101bc5765708a1916fbe9d4e8da091d1e4052a1376d0bbbb43976f16fd186c2d80ee93a326ed22cf4034ad30d6d6848bd5a30cdaac86842aba49e8ed27b18a5ef40a1a52f7d366e0c6d23e8691a0fb8050ed1ef8ea1cad2806b3f6dfed27f59b212ed293bb4a125e04374462ad1054747832cea5319b0366d062744428d88d29a11a1ef27c14c06b6d294568050de056441918ed28e14a06c5898e1449b9ef2127bc19fca9dd9b4733ca2a732a714e2896312833496a3b18a9aed22e5029893495daf685fe90ee4d28a8528dcf3c92eca911b472183d04dd02251b78423545ef6d188bb4a555117094a1b2981befbc742ed1034f84d4ca9895b4477ef0e17b86c451c819bc3d2d1c2158a4b7cb00a0e0693d1e41b9b7d2c08273477f766cc092aa1f4721b3626baea046f2a28e51de49bc73951dec7b4ab3409331bc6e7588dd1b424f6d1475a73746f131d8aac2c0a905b88356f1f29789255e1b69b42e63f15df48836c4a701b4960b2a643b49fbed11bd4a899e9df4b94
  | 8, 8 => 0x41629f61880200540241a004c1400000fc05006c330001fd80180080380050d40000fac000ac01003400800809817407801c1b80d80000300000700040100680002ec0847f8014ddc00000a70c0000d005c2a000c18822c0423a00200101c40880e40140140000a00100a6b3409c01c0600000041e001c01800ed242b80180005403ac00004000400000818000c0000180400101aced40041e0000000004014018048002b6c3b00000200000c037c0940028fc0100140000000080102380000080000f00080089680bc0f4004008024024095e9c004aa00180080022f80f401808400158802000c1995c818c00006001c045c3001800002002000408c3580340b000015c0000368181a403c01403801004c0407a403023001404c0e800800012408802c4340c802c03c24005c02c09c00c0100d007c006ccc00400404408802c01800807810803001800005806c024008000018009c8801559c0040580216c80b811000800005000403000000807009c000001dd007c00000413c12c00427400007000000000001006c0200000ce2401100000ac1517fc02401001002c4ec0180d800000000400408801415c04c184001d7001006000007005808c01c00c00807801804e65c0a801187800000403c060000020065fac01c0c800403c0040280040062cc04000002400800c01dab00000a000c09400c06c0000ccb7801c020020030008300004052dd0001abc00014429c01402000c00004810c0f411808c0100298f81cc00000c00807c050010008006f040480300a003c00c064000b08014fb000c02c0b4534004000ab803c20802800008800400009de98b49e5a3ac03004802417417006003800011001c03c00006000c008f84004000034004024018024000fd4d6001c000002b252857c80463ecf8c04802dcdc00c0000300e40000440c80280040429c101c0180000700000080dcdd41bc0000000000b800000400c0140000901047580001043c80540dc0250a4000005a84006e6001000c00005eb280e8004008f9c0bc02000008eed00801c926001c07800000002c03c0e00180040100000adf2c62c004100000034002cc400000003800403004407406400000000000abc8000d9c0340480080092ec02401400402011006404c01400001400005c02c150074014015aa8004016a0400c00402135c001ca800c0007d405000c038000128158000009bc22a80080000240b800a03007400400405400001800000400002c044000004004a0404800000c0040140500000f003801c01401c009c1800801c007a7953ed06dbb46b7ef1a533a3b1529d71120ed6c1751988caca0d15a78426d1bb17218c5104ffb44bd6d005fb4293cbcbc79b2045e1c435014cd2a58513933c6a0f5b4487d1c891685d26f0ffd32777c0a5487215c6f1e89085a5e6cc50
  | 8, 9 => 0xa02380244202600000bc08800c23c5580880040347b44e80a809c65d59c1f4304c1800873d52cd400183f02f85de878574ef81e802c26c1941200597441c40680000002f44cc18861000004c0281840080040080581a0014060000302ddc0d6c8c13c02c0180c80000ac0484480040482900000685c64541a048c0000000080580640f800027802c2d0030020022aed63c00007000015c540009a7c4cc0747bc068026ecd05c0047cc0040040281141480954487b422406002400801403400156804801807400cc8c0aef0c0580ec30c06429c3802303ac00c11003809c0ac0e40200700140240541c40540000440001c00000021ac144050db80240000828e801d9a00189c00005f80040c40a023c0040000426cc1c430c0fc156e080540000046ec1100026c00000a405c06000001806c07884000a29c0d00300140041781c40f806006c1e01940018d803811802c02c0e46e01968d806005c11df200e40fc06800c00c1b80214a80059a800003800000008809809a6d80a4009df81bc0001305d81d80043b82a80a00cc0cc2b6808000090498e1402c0a008153400800400c1640f4e000002cc0798581440000a614004547011d9c804801d1640bc0001bc6740700340dc05000401400001c0140140580401b004008c418032219f641c80380600a6c980000000180080f04ec18d79c000024080a840e80041440981fc13000c00000800c06853405a5423a400c0040040968bc0ac0453d88b001c0081b40081dc0c46f80bc0f00002580100c665816808000007d02427c0380380b400400000e9d800000800c02800007
  | 7, 0 => 0x83539e330a27b45c8f24aa1923e66c6d58fc8ce811a8419b922d4c7d0535d1cdba261b489cdb1154beb84491701b5b314814c3e487f1b8d39b46548d60ccdcae54e21dbb2b0544a594f8a0cf2905532c6e493fa9a53bd4e76bcededcf95b518889e499b3d357707499ba24fe92e44bd202d1456be538d032b699d327d88d0eb53ac873b0945342f94e079d1dc6f4c129d0020747166d1c0e06d0eb4e48f26d3e9d3913a612371b69508d41bc28ccd283beca21e14a6be539f366d543522bc0f9aeebcdb426d7c14bce81286efc8a2eb1a8d351eb566db62b604d2e77861b8ac1341c13e0704f3470d353e68db13ca1e414a913971b2f1aa2649ce3f284eb9d0790ae6d01b6b5ef945022c1c34c6ae2c194a4a4d43b470534a053cebe74c37451d14689a0349db087492a3cc55e8bb1d46ebf3232999d2984f3b391d144d4c61c53abc1235d4c4de688941b538d786e6ba4ac2154c67a92874f4e53d5399cef90379b421b44837d321786d9b1d311810f2831b549934b17538e592f6872353bf4778747ebf24e63222c06c8b0dc22ed994e09dd2eb84eca4c169c4e896324d2b071b28d38a1e2d44d4bccef93c283d3214e8d3451d252c6d3a246c8f1457c222d304f3a899b5fc34c4c253004942053492e73476fc1a6c4cf915fc8da66aa8414d25acdca26a2cffcb03afd382d34558c4aeedd2bae1986c5a8b93253919e619b3a34458e1878539996eca893e96d53b8b72c0558f95ca51ea812803749eeb93476e1b507b402519b51fc8e82dca25ef4d8bf3e519747ba623c2034c4cd52dafa8b1e4ccc182694f0d3073e8b168d2c2328b438c0ca0c89170531cb64e093c4c8f06e5e3cd19f6492371a18af33094d1c85c5213451c35d1f23c48eb8534283199b0ce72839b50e3283723d11c06db1d539bf11006b9b53054c18f53106148922cec9b948b21a2424d2f38f3b8704f32c34a05c73b69c9b6dbb4c8025349df2b5d422de894a2319282228bae95306b8f52834bdb08ec97fa252d527ae1c8d1d68d7c1a3578d2a6819a14f34e73b539fd53b89b538c3e8db1651df8f4e0533cec448d43fbcdc98896b1229be14c4d23eca0d23085b6a5ed4eb0316acf34c7a541537d1b79a1d0078b0726caa0ed024fdbcd42d0e28351e6d33f2b9d3a91d4e868bb0dc94e976a2c89d345b53d470543ae13c87066d33748ce3e8d41ebe80dd28867d39168748cb3aca0f2a1223cccd14d09d4eca0ef43bed31cc7486fc22e0fd236c2cd48f34c281b9ab04623f4d39ff124745428d20fb5245024154c5fdc8eedc6d3689b40311c582d1e05d2b6c24e22ea89395536989236871d2a094c91f4fca0e6d26fd301410ab761a4d168b6cc5329a48d84cc4ca348d9b3cd09ef2b2991b53c34e7a192832f4e95b3a0a0e8b38e4e1538f31844282bd447c251ebc31ba26
  | 7, 1 => 0x2b26438346ed000018054900804073313b8ea1035583c0a9802000c80101ae8260f01801b606240f23004000041800170040a703419c3653028c40001088010e0f2e85800050000ecc0203000a6011b870000203001f000400044e5228002a001041082a2c020240012098200a0f04810465d010201ac900810040d00074000500018013d008385c240005000000900c08051738c0e5434cc00803000000001028000005003c8241a0004c040a040180203000148cc153152e4a3204d17874e5359a61f1446be9b6d98b03d7d2256cf82833e685e6dae9a348dd356c2a250ff4458c9387913b1b0a25f26dfa265395e44a42b17046934470d3aceb225cfb517808bab44ed8174e594bfc4554c7eb9982214835e53298f28a269e0790dbab03ee4154daf0d1ce0947a4c538d8b4e3c344ebf08b040538a186984ccfcbe08f6c71b406c8b3a237ab18fb1c19b5e888b0bbd31c613e84139de1f4ca014ace3f2a372185f074e5d0a2e3c4e47fb3e6e8b3b4d145ebf0d41e8530d4b30129a248dd4c31dd3a3e13f6bea2e088899b3538fb0f22
  | 6, 0 => 0x2ac4449e0c030700100504701a05f00000736f002040054375b26200b5e1776da268badf3c9b1c484ee35594a178fdda2d6a0268786aee273ba849b3781ff2d9faae2de32b619c96be57a2ad248248f4d96736881f320b621986887ca2b66da2326ff368366e0a59d36646dec4b4d1396887ac3c922eb52f9f68a5622a7c9bb5dc4928db15126a9b34d44de87
  | 5, 0 => 0xeddd310ec7
  | _, _ => 0
def gbMeta : Nat := 0x10010001000128048005000ba4a3c029806298926073e1598c61603f60bc54b0b005100e219248008000d0461c000400060000000000000000000000000000000000000000000000000000000000000
def gbPos : Nat → Bits
  | 0 => 0xf803e07ff801f80ffff00ff01cfe7ff0fc47c7
  | 1 => 0xffffff81fffffff003fffff0e31f8e3f1ff8ff
  | 2 => 0xfffffffe0001ffffffffffff03e1f03fe07fff
  | 3 => 0x3fffffffe000003fff00ffc01ffc1ff80f8
  | 4 => 0x3fffffffffffffc00000ffffe0001ffff00
  | 5 => 0xfffc0000000000000000000ffffffffe000000
  | _ => 0
def gbNeg : Nat → Bits
  | 0 => 0x5861e01658685886d4b18f900c6e36f07c43c3
  | 1 => 0xaaa4a580ab2aaa90415496a061168e160dd85d
  | 2 => 0x354a4aaa0081352b1a6b294702a1702ba02dae
  | 3 => 0x183734d35cc0101938fc18bb401db41f680f0
  | 4 => 0x6039c71c6f1c7cde002020ddfda0001db7600
  | 5 => 0xc7f000000700060e000c0c0efbfdedbc000000
  | _ => 0
def gbAtlas : Atlas := ⟨12,rawDecor 63 gbPos gbNeg, (repeated64 0xfee8eac0ece0c080), atlasCount gbMeta, atlasRecords gbWords gbMeta 12 6 true, (fun _ _ => 0), atlasLocate gbWords gbMeta true⟩
def p10an003Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x7a47101080b78bbb23b3ef772febcbe7c3e37b837fbf73
  | 7, 0 => 0x3d28780050c9078d25d899d0650ca18d061878de8f8d32880838e251892e7467a3a40b891e9637a024118d069007e1e20b
  | 6, 0 => 0x40c0004cab36d96a559a6df246930353a5d83
  | 5, 0 => 0x4a4
  | _, _ => 0
def p10an003Meta : Nat := 0x2000000200025008000b001229470008000c10a34002000242416000200020000000000000000000000000000000000000000000000000000000000000
def p10an003Pos : Nat → Bits
  | 0 => 0xffff801fc0fffc00ff007e00847c3ffc3f8e38
  | 1 => 0x7fffffff01ffffffffffff078fc71fc3ffff
  | 2 => 0x7ffffffffe0000fffffffff80ff81ffc0fff
  | 3 => 0xff80001fffffffff00007ffffff0ffe07ff03f
  | 4 => 0x1fffffffffffff8000ffff00007fffc0
  | 5 => 0xffffffe00000000000000000ffffffff800000
  | _ => 0
def p10an003Neg : Nat → Bits
  | 0 => 0x6ee5868fc0972c34cb1a1634843c1b7c1f8e38
  | 1 => 0xa22aaaa2cb015595554aaa950585470d81b6db
  | 2 => 0x445354d555aa0040a6b34d66b80ab816ec0b6d
  | 3 => 0x8f001819a64c9ae6002071f85ad0eda076d036
  | 4 => 0x860601e38f1e378f8fc0040ef7f00007b6d80
  | 5 => 0xf07c7f0000810380c0c00180f7eff6db000000
  | _ => 0
def p10an003First : List Decor := atlasFirst p10an003Pos p10an003Neg 0 0 0 3
def p10an003Atlas : Atlas := ⟨9,p10an003First, (repeated64 0xfec0eac0ecc0c000), atlasCount p10an003Meta, atlasRecords p10an003Words p10an003Meta 9 6 false, (fun _ _ => 0), atlasLocate p10an003Words p10an003Meta false⟩
def p10an023Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x9c88db4010e83c09849800001c00002508c02810040f6be373eb030b7f6f17871f277bc71b1307bfcfa7b723772f632be7afa3b367bbcb8b5eabefc3838f
  | 7, 0 => 0xd08828f0c701ba55002421440000cc0558a5e2e50c290b803d284264e5228a224f84a409bf0d8c4adb15e894a077e35384a80fd31f983944a2292bb2490133449e844f1c9d172876509460ba0131c45f044e96a4252805e06d30942031046406cea28a170c7a40bca063996eb15e0d4a02
  | 6, 0 => 0x12c0b4e0db43f4c9743
  | 5, 0 => 0x1b090a98
  | _, _ => 0
def p10an023Meta : Nat := 0x2000000200026008001d00293187800a801a0cc38000800144314000600060000000000000000000000000000000000000000000000000000000000000
def p10an023Pos : Nat → Bits
  | 0 => 0xf00ffffffffe01fffc007f800407ff8ffcfe38
  | 1 => 0xfff00fe001fffe01fffffffff838fff1c70fff
  | 2 => 0xfffff00001fffffe00007fffffc0f0fe07f03f
  | 3 => 0xffffffffffffffffffffffffffff00ffffffff
  | 4 => 0x1ffffffffff80000fffff0007ffc0
  | 5 => 0xfffffffffe000000000000000ffffffff80000
  | _ => 0
def p10an023Neg : Nat → Bits
  | 0 => 0xf20ab569babe4156ac2a658344037786dc7e38
  | 1 => 0xbab206a288575640d59aeab55818bbb1c506db
  | 2 => 0x5b5b5405116b6b6a8050735e6dc0f0de07b02d
  | 3 => 0x646468d63d8c8c8d1ae31c6b82ed006b6adb76
  | 4 => 0x808001821f1f1f1e37c200c0f77dd0007ed80
  | 5 => 0x8f8f8f1fc0010100038040700fbeeefdb00000
  | _ => 0
def p10an023First : List Decor := atlasFirst p10an023Pos p10an023Neg 2 0 2 3
def p10an023Atlas : Atlas := ⟨9,p10an023First, (repeated64 0xfe88ea00ec00c000), atlasCount p10an023Meta, atlasRecords p10an023Words p10an023Meta 9 6 false, (fun _ _ => 0), atlasLocate p10an023Words p10an023Meta false⟩
def p10an045Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x91b804c3a6ccfdb963c1bf764d1b7
  | 7, 0 => 0x20520c69423011a5210474233
  | 6, 0 => 0x774a429307769
  | 5, 0 => 0xa0269
  | 4, 0 => 0x68
  | _, _ => 0
def p10an045Meta : Nat := 0x20000002000240070007000d1906800200038c628000c00142314000600041087000100010000000000000000000000000000000000000000000000000
def p10an045Pos : Nat → Bits
  | 0 => 0x3fffffffc00ff00ffff003ff8438ff3ff8c7c7
  | 1 => 0xc07f000fffffffffffffffff07c70fc71fffff
  | 2 => 0xff80000ffffffffffffffffff807f0f81fffff
  | 3 => 0xfffffff0000ffff00ffffc00fff800ffe0f8f8
  | 4 => 0xffffff0000000ffffff0000ff00
  | 5 => 0xfffffffffff0000000000000ffffffffff0000
  | _ => 0
def p10an045Neg : Nat → Bits
  | 0 => 0xd9b4dd2c302fc0cbcb063798418771b78c3c3
  | 1 => 0xc02d1445555554b55555a5aa05c30b470b5d5d
  | 2 => 0x56802889aa69a95a6a6acad4b805b0b815aeae
  | 3 => 0xa74eb1e00c0e3e6c0f8f7018dee800eda0f0f0
  | 4 => 0x408c100304fcf8f8c0380e0ef7fdd0000ff00
  | 5 => 0x3870fe0e3f800000000c030073b6eef6de0000
  | _ => 0
def p10an045First : List Decor := atlasFirst p10an045Pos p10an045Neg 4 0 4 5
def p10an045Atlas : Atlas := ⟨9,p10an045First, (repeated64 0xfee8eac0c080c080), atlasCount p10an045Meta, atlasRecords p10an045Words p10an045Meta 9 6 false, (fun _ _ => 0), atlasLocate p10an045Words p10an045Meta false⟩
def p10and001Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x70031a6d7548081081002d77f9f5b4777834bc3cb9be7e3bb93439773db237b53efbfb78bebdf2fd34f05b3
  | 7, 0 => 0x45900b02408c0241003578640c301660bd00a5b5076926c30c17197126da6d531c8836430690f3d0d7a1920225845111a21f436a56d501ca41edc3a1ed511e4935236a34b3d198d14ec19a60a69a9534f44de88d2117a1efc41f8acc8b
  | 6, 0 => 0x88401857b7c0c827e1ef27ae1ea33f8299d792a1
  | 5, 0 => 0x465
  | _, _ => 0
def p10and001Meta : Nat := 0x2000000200026008000f002131878009801510c38001800282416000200020000000000000000000000000000000000000000000000000000000000000
def p10and001Pos : Nat → Bits
  | 0 => 0xfc00fc0fffc00fe01ffff80031e79ff87e31f8
  | 1 => 0xfffffff03fffffffe003fffc3e38e03f8ffe3f
  | 2 => 0xffffffffc0000fffffffffffc03ffc3ff03fff
  | 3 => 0xfffffffff0000003ffffffc0ffc0ffc03f
  | 4 => 0xfffffffffffffffc0003ffff0000ffffc0
  | 5 => 0xffff00000000000000000003ffffffff000000
  | _ => 0
def p10and001Neg : Nat → Bits
  | 0 => 0x2c347c02f2c349628db658d030e38ef83e30f8
  | 1 => 0x55552cb035595aaaa092aa543628a21b06f61b
  | 2 => 0x9aa69555400404d4d6393599c0155c2dd01b6d
  | 3 => 0xc0da6999ae60040323c7e2db40f740fb4036
  | 4 => 0x300e38e2e378f1f1bc001036dfe0000edad80
  | 5 => 0xe3f80000303808181c020603bfbffbb6000000
  | _ => 0
def p10and001First : List Decor := atlasFirst p10and001Pos p10and001Neg 0 2 0 1
def p10and001Atlas : Atlas := ⟨9,p10and001First, (repeated64 0xfee0e2c0ece0c000), atlasCount p10and001Meta, atlasRecords p10and001Words p10and001Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and001Words p10and001Meta false⟩
def p10and002Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0xc02cd2801c001718000000401a3c00c411eeb735b47bfd3b37b83b72f9b23c35397438bdb7f15e7bbadef9fdfcb934f77e3d74b
  | 7, 0 => 0x3898c35c8e5a3425a3404785002c0251e1680d0e0818000340bb0001501180808095134c7a6e8a7ce858b0a0260c4f1e9d23327926e94cd7e3cf44e862c3c576429a8214449e049352a41e834a997a332c6136224a09d0e9311066bd17952d2a74e68caa08830332a9629ed1883d071654d3f187a172381e8a3d1f9fa2936cbe6ca8e099b2a5d3f024e09d00f43de8acae0479b100c666ced19529407a14d4a959d093079c46ccd17e250249f80a4ce7a42132a5f04e9d91073c60366c0c5701afc32648a6d139810a58f6042857a212060a6524d1
  | 6, 0 => 0x1d22acf0042241860000805261838000ac0231a1831632f00300950af4c49f3a6271a0253d06409a089b4ae6c5a529c71294a16946d12620e9ce13aaa4b24b497807b1f2698e057be256842700d47550356ae1f214e0ec4168e27a095a8494510edface8717d826a2a7010e09d78b6f2a62444ab9c025beafa4b5a8bd625b6aa73d627ad43168a2d005a529d17809542de01ad8f504627058b1750871e227084e857027dc4ea21
  | 5, 0 => 0x14b22da04196601b469882a6d0e0f1c0b3904a508e631c1d9e46651ab0657a13884a6e0ea3520753127408ea4922cac425a08e001c33
  | 4, 0 => 0x72b
  | _, _ => 0
def p10and002Meta : Nat := 0x2000000200026008001800223987801300301ce3c0080012ca71e00160032128b000100010000000000000000000000000000000000000000000000000
def p10and002Pos : Nat → Bits
  | 0 => 0xfffff801fc07f003fc01fe00e03cf9ff8b8e38
  | 1 => 0x8007ffffffffffffffffffff01c7ffc3ffffff
  | 2 => 0x7fffffff80003fffffffffe070e03fc0fff
  | 3 => 0xfff80001fffffffc0001fffffff80ffc0ff03f
  | 4 => 0x1fffffffffffe0000fffff0000fffc0
  | 5 => 0xfffffffe0000000000000000fffffffff00000
  | _ => 0
def p10and002Neg : Nat → Bits
  | 0 => 0xa6ee5868fe04b0d32c699634e01c78ef8b8e38
  | 1 => 0x8a20aaaa2c595654552a2a9500c1b3c1b1b6db
  | 2 => 0x1447354d56ac01039acdcd66ee060c22dc0b6d
  | 3 => 0x58f201819b366b990081f1f877680f740ed036
  | 4 => 0x60840601e3c78de3e3f08040bbbfd0000f6d80
  | 5 => 0x7f07c7f000000e0203010180ddf7efbb600000
  | _ => 0
def p10and002First : List Decor := atlasFirst p10and002Pos p10and002Neg 0 2 0 2
def p10and002Atlas : Atlas := ⟨9,p10and002First, (repeated64 0xfec8cac0ccc0c000), atlasCount p10and002Meta, atlasRecords p10and002Words p10and002Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and002Words p10and002Meta false⟩
def p10and003Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x300000eb83238bb37be3e773efbbc3cb
  | 7, 0 => 0x7800244802160c0418690042edcf54fa8d2206a04b3aa8da46b224a8a441242b2774ea8855ce862693a8a3d3b3104f2437a1c69d0693fa38d4ca9d430a981dbaea6f533a
  | 6, 0 => 0x7000168734aad000b0028708d1321a4e855c1f5617214e0b1de55016216145780f718c47c71b4c66645843a3793d5c71d680d45b51d6f85983ec72e06301f21963071d7ec1b706a31fd0d6c85b82a07a5d746256884d03d0669028075545840550db426b07ac65a25788
  | 5, 0 => 0x1990000043909b28e946b6b16a996c6654d3669d34d46
  | _, _ => 0
def p10and003Meta : Nat := 0x20000002000240080006000d31068007801198c38004800d4861a001400160000000000000000000000000000000000000000000000000000000000000
def p10and003Pos : Nat → Bits
  | 0 => 0x7f803e03fe007f01ffffc03ff860ff98b88fc7
  | 1 => 0xfffffffffffffffe007fffffc07f1ffffff0ff
  | 2 => 0xfffffffc00007fffffffffffff83e1ffc0ffff
  | 3 => 0x80003fffffff8000007fffc03ffc01e0ff00f8
  | 4 => 0x3fffffffffffff8000003ffffe00ffff00
  | 5 => 0xffffc00000000000000000003fffffff000000
  | _ => 0
def p10and003Neg : Nat → Bits
  | 0 => 0x65861f03961a4b10daf2c63e78606f98b88bc3
  | 1 => 0xaaaa4a2d2aca95520825525a802d16ab1bb05d
  | 2 => 0xd354a554802066a56359aca51b82a155c05dae
  | 3 => 0x6018379bcd734020327e3f063df401e0ed08f0
  | 4 => 0x6039e2f1bc78f9bc1008082edbda00f6ee00
  | 5 => 0x7c7f000301c000c1c0603030377ffdfe000000
  | _ => 0
def p10and003First : List Decor := atlasFirst p10and003Pos p10and003Neg 0 2 0 3
def p10and003Atlas : Atlas := ⟨9,p10and003First, (repeated64 0xfce8c0c0cce0c080), atlasCount p10and003Meta, atlasRecords p10and003Words p10and003Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and003Words p10and003Meta false⟩
def p10and004Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x3d608088b5b4bc3bb5365dbd397e7b343cbdfef23d79b
  | 7, 0 => 0xa0e20e09d50a14018208b00a6b8a1458d12442299e14d61b21518d42543a1b614b938a5626d1e54f8d1ca2241b29e2950a8e26d88b4c6d3e6847a2d9ec299a0417a1216d890696d47b0822951e06d978a3668d1a34b899a462
  | 6, 0 => 0x2d02820665a4044920040000001c7080000a040070c00011abf6272026cad698577d6806a19be76b7f1da6fadb676e5518f5501295c723de86519a40d3a37e8976ba28c7a15d6e0a291b62198a1b7a12ab94219dfd43ba905caf8176d57507b8a1555490194158afd28d48168f5a15541e06e51a5518648b7898815e565c85e012dec82d940b889785
  | 5, 0 => 0x102f8030d4c713258d555354d6b3df4e97325cd6a3aa0d5739aa821395cf5a
  | _, _ => 0
def p10and004Meta : Nat := 0x20000002000250080009001231470008001618c3800840100861c0012001e0000000000000000000000000000000000000000000000000000000000000
def p10and004Pos : Nat → Bits
  | 0 => 0xffff007e03fe007fc03f807ff8630fff1718c7
  | 1 => 0xffffffffffffffffffffffc07ff1c3ffffff
  | 2 => 0xfffffffc00007fffffffffff83fe03f81fff
  | 3 => 0xff00007fffffff80003fff803ffc3ffc1fe0f8
  | 4 => 0x7fffffffffffc000003fffc0001fff00
  | 5 => 0xffffff8000000000000000003fffffffe00000
  | _ => 0
def p10and004Neg : Nat → Bits
  | 0 => 0xddcb0c3f03961a72c6258c7e786306ef1718c3
  | 1 => 0x4455548a2d2acaa5524aa4aa802d51c1636b5d
  | 2 => 0x88a6a95554802059acb359551b82ae02b815ae
  | 3 => 0x1e0030679acd7310083c7e062dd43b741da0f0
  | 4 => 0x10c0c079e3f1bc7e3f2010183efbc0201ede00
  | 5 => 0xe0f8fe000301c06030006060377ffdbbc00000
  | _ => 0
def p10and004First : List Decor := atlasFirst p10and004Pos p10and004Neg 0 2 0 4
def p10and004Atlas : Atlas := ⟨9,p10and004First, (repeated64 0xfcc0eac0ccc0c080), atlasCount p10and004Meta, atlasRecords p10and004Words p10and004Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and004Words p10and004Meta false⟩
def p10and005Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0xc04a4b3081235b4b231d9bca9377832f4373978b9f47537b4f7f
  | 7, 0 => 0x74702c10206b022b69d582a2d287b00c696061400204004211404480405054a040005541a235281ad3e04fc4b68891e88f1bc25f12db24e84181260a220e31a214b609d292682d89072419264495a26519dc66714bc67499fc60eb9d4a244a2253eb91a13e890311484e8cf108534a687a21f8c7a2503129b067093ae34089a15ae39a4a6039c61462988e724120fb14faa34265228a88da09713da52323dc5164893258ca630f726501042852e16b850d2ea7aa275138aa741850a348a6121eb9bc65eb853e20c811e5e893c674385163451dc07f04ea4a527a3d172
  | 6, 0 => 0x1c14a61320143a012d560232479c3d75233902060084100b02106c34160f1d044b18160e150700006d0009001f050110000022a241100020050b0002000909000000a14472a2d51b230ce6e46aad5b5974175e4cdd4fb245617a074b0639dc2723c0c2dce4e0bf6194e3cab156aefa57322e9317ae85c13e87040c56b2b589c45bd16ba0aad2b5a4698893973367c3197815073a5d1be2591416ae23694e00daaf4e85c50edc2d3957a326ce4f9fa9268ed568c5794bd17d0ab3395e639e30edd9023d40ed2af203505a6dca897fd0a63da5accab9cc6d55975c2edcfa60bfbb84e4b88eae185c34514f7169d8cad695c9aab3968230b5862fe8731c6644144a6616bb343d3dc811f44989aa8c5d4278eb7231dc15571e86f5b6a2ab16c9adafaf90b6af6eca9d356a22a8a5aad58b6e2b98ac6226b52db29a7316395e9435294917a40466eec9eb3104ea98f431dd2f236d009ccf08bb722dca0994fd54b4b16f9ab4e1ac7f0026665d943d5637d451a2c63fd043798dfa19ca1a67235d61cf96310cd51ba589ba82e5d6a7658c2feb0b0adad4e
  | 5, 0 => 0x18f38c55c004382243043740040007500108f4da1972939305389390f3f513280390431813999394939ae644e3a97422c3544397635b046534d63399e3556361f394439352a8039807c01355a539a3680259b464a36b33921537c3b878664ac293d0a045a3e42296636402c03
  | 4, 0 => 0x444
  | _, _ => 0
def p10and005Meta : Nat := 0x2000000200025008000a001439470014003520e3c011002d0c820002c005c130b000100010000000000000000000000000000000000000000000000000
def p10and005Pos : Nat → Bits
  | 0 => 0xe00f81ffff801fe03ffff00ffe1c6661f88fc7
  | 1 => 0xfffffe00ffffffffc00ffffff01ffffe3ff0ff
  | 2 => 0xffffffff00001fffffffffffffe07fffc0ffff
  | 3 => 0xfffffffffe000000ffff00fff8783ff00f8
  | 4 => 0xffffffffffffffff000000ffff803ffff00
  | 5 => 0xfff0000000000000000000000ffffffc000000
  | _ => 0
def p10and005Neg : Nat → Bits
  | 0 => 0x618781cbe58699621b5cb18f9e1c6660f88bc3
  | 1 => 0xaa9296006ab2aaaa41055496a00daaac1bb05d
  | 2 => 0xd5292ad5000814d4ac6a6b2946e05557405dae
  | 3 => 0x60dcd66b35cc004064f8fc18b768783ed00f0
  | 4 => 0x180e71b8dc6f1f1f378002020dbb7803b6ee00
  | 5 => 0x1fc001c0e0701818380c0c0c0fdffff8000800
  | _ => 0
def p10and005First : List Decor := atlasFirst p10and005Pos p10and005Neg 0 2 0 5
def p10and005Atlas : Atlas := ⟨9,p10and005First, (repeated64 0xfcc0c0c0ece0c080), atlasCount p10and005Meta, atlasRecords p10and005Words p10and005Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and005Words p10and005Meta false⟩
def p10and012Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0xe4a0004ea1014803802cd38838718032a240bf4f27cf8bdb038107dfa3634bc77da7e3af6f268fbb717b57476b5f878d7f0f1f9bd3ebefc3b70be773433fb3cb1b53ab3783933b135b17d7772567339f97
  | 7, 0 => 0x1a044620300098203700024383716848e4b10123c22cf0002810050100c0400048000e001b8643a015d00c18a30a820001d013600c050519c1af30789410080340c0204088002a0023054080301ad088145100c0006000b0040002001ae16078915410130601c00821120589b813445b6f401e47a4eb43084dfd197bb484a211100e54dbf31981b4f09f4ac52455d14a09e6e3c00a116b6a1f14bc16691cddada7a36b469690891b54210c9519420a299286c12e90c34f224cc271390c01f802342a527186902136ab9e7910354614cdc9d472c6258b411d7184d3b228a09b320882608eb5ca9e885ebdae10ebd297d374a29a76ad687d1483c13a1461d17e0d2ada15d11f9130d12e55693b09d2e71090623444402b1cbd439d2087e2d4b09f4e36b78a24ab0a581b4c47d6ab6c1a79ca8e802d4036801d3037fb91c1640c3ab4460ab5dda613eb24966f77210d34d39d391455f6e37ed69d640a1f5cb6c29d8481d2181d2aca61b1c0e113b6d39523100238b51c27d1d320882b9368821933d25fa3e94821e5d25ba21c7420d09fd04da20e1880b2846992c11a862cbd11013c538823241ae8001d445ec2f2c628d1d1580065311b3449f4a1671c3609d4edca60093d2457a3205f57487e38028ca46af430a294cc3c68d67d09f51bca641ef3c35d4e3c86922246c1b4224426cef0002544caf48212715e55ca06341d7047a812ccbc7585147e20b3c3141d0fa04da112a826610036401bea912853bd27414a976883001956523746808e2d2088c306916d4c1e846936b8c49147655a10a88a4f2ab0fba52815ee079ac8384124
  | 6, 0 => 0x1004318855de408c0002ca039200845b00070240028acac3820ac0090b0240001c9f18a601400801400180028041800f8bc2000bc00001de4040408041479dc0004240324a8b400080c047c38056c0040011c1cbc040411ec20000028040002edc760fb3e52a933780f8ccedd80dd52868df73613522258286c185307ed86da927b6184d8c7e86f3310938cd603e34332b236bdaf601b623f36a2cf1f7382bbc7ade0e5b58cdc27eb6f582d6a9f788debc57258c2a984acfa808041ac588d0de4a4a5cb184ef009e8e7e05d981a14d4576de986dde05ebc24a488802c7423e6029beae52635e0aead64da66ec50d53460005a8a54a4258085ed05a0de620a2709d894b54b551215c083ace586f88b09b584f809e72055246fab918889eede68256a372600b4634bc1dd80d2017cc4cd9309982a989b6a41598347c018fd0ac405883855353e0e460ef620aefb7958f12e82524070379b8cc94e5ec77760279040dc99eb27f637925fadec7b8719ebb6a8124682b004d1acb81c936b1aa0dde19361898ede391f282667153f022802d2b395ad63543e626e7c37af10eccfd5644703f2018360d1d8329187d48f10613565cefa95a8cdf019d868552a929f4dec66d13c0032f153a6dee0481a12a01b35434bc5b36335590996f8bc75ce14a2d62ccc69832d50868dc7d6ebbc11ab20281c6fab15013a831fa9bd26b1ec71d838d893cc6b1bc6f31196c15560d4
  | 5, 0 => 0x87011700000a000004280300044c9105850b210d0400010603370301031e025f115276000513001e5b500a194c260204010000180c0301051200196f411d01008008627680c04a868015afac4a383896524335a43493afc314c7a9bb79b98509913d4f9a34659d3d88764a43acbb3a1451861a963580afbbacc36b856eb9a49a534a52a1a9b934134a3768046b3b679e74b92da44a26a41526b3537b9839afb96b8f7308b22f629a8e093e3f804491b94b0c79bb62397f41731dac3dacb98048a47668763ead980834026ec3989a802e9876a9aca92f802c4f046385a42c3e6698c0a404b2b973313620ac2f633ba93db23d3421af2f2e40910980779d859a098067acac638f8b777b3191314aa1b2c379c34e1a9804792f364036a4809ea4774a5e8b396204443f91ac8815430c91c3af3d7b1d98679d2f368051269716a439683974c344ad689a9dbb534d3874a9c373679844b2acb2bb672ca49e1a7444669dac348a
  | 4, 0 => 0x36014021c3c000204078045d04e000192000a8eb255c1ef66fd9872449607475d8b722f720b284a15303ce532a48d14e55894768309499f5de5cfa73d46354270a7247d82b942d5d323ee931c83
  | 3, 0 => 0xc1f86f86f10
  | _, _ => 0
def p10and012Meta : Nat := 0x20000002000260080018003f4987802e008221244017c0329082000800124640e001900221185800080020000000000000000000000000000000000000
def p10and012Pos : Nat → Bits
  | 0 => 0xffffffffffffffffc003fffff003fffffffc3f
  | 1 => 0xfff007fc003fc03fffffff000e1c63f8e31ff8
  | 2 => 0x1ffff800003fffc00003ffffffe07c3f03e03f
  | 3 => 0x1ffffffffffffffffffc00000fff803fffffc0
  | 4 => 0xe0000000003fffffffffffffffffffc003ffff
  | 5 => 0xffffffffffc00000000000000ffffffffc0000
  | _ => 0
def p10and012Neg : Nat → Bits
  | 0 => 0x6372d96d3755c6c6c2911b6ad001addb6d7c1b
  | 1 => 0xadba45b4510ee22b59b7ad064e0c62f8e30ef8
  | 2 => 0x16db6d20a22b6b620523ceb4eee0743f03a22d
  | 3 => 0x18ec763ac7b3b3b3ae3888188776802db7f740
  | 4 => 0xc0000003043c3c3c37c2f0df0bbbdb4002dbb6
  | 5 => 0x1f0f87c3f8000000380300e00ddf7fb6d80000
  | _ => 0
def p10and012First : List Decor := atlasFirst p10and012Pos p10and012Neg 1 2 1 2
def p10and012Atlas : Atlas := ⟨9,p10and012First, (repeated64 0xfea8aa00aca00000), atlasCount p10and012Meta, atlasRecords p10and012Words p10and012Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and012Words p10and012Meta false⟩
def p10and014Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x1b24701a1da0060462c3640db82af8a332d0fbba303c34b1f43cb232153df5b13d3d79b3fab75efb3763be7a797376b67
  | 7, 0 => 0x109505840c9a2744be04130023080505048006171a1b3430890400908400068309800283c5b72580c180050e188158014f24ac8009801407120183ee1161149692cd0018a08080000100818a818b0004801d1ab2e07d0d238a505cd1957b8fa45ecb9d6216c0a14236e3d9d6e985b8a94330e0a1048a728498f8689b8f20c5a6355455c123404303d9295172a614683e96610f4f31a7144cc3b214361ee7c6e255983d41a684ae2a5222130a503e993a00fa495ac46cf952d47328f051066d447689563329c9e04a671bf1529c8d18af606283d997d16a782485a4e16138823234e32cca520d26946c2858a51833428483e8995391b31ec7c8dc5398218a9033ecf3b38df7256c0b6297c4d14668ebccf1fa14b3284c1d5c57c0931d4e334845738d33268ab4966884fa5d15036cc5184fe167824aa22db9345e684350f5798f658a714d1b9520b02a350228c41452b40b50468f7d1f4a6287050a0a540d3715e353e057a075328682ac241be368146652d07d1aa7515c5b4d8a5b0ad40eb04bdc69441e40ecc3d917d491b818663e95518d133de428b5c7f1c487dfc1c8d8600ea381f4e8c58a1191381ecac8902028fa21a29cd1e41412a923513d88a199138956a3d8969c033611510f583b40d1324f13da410b92211b703fcfa5c12a80e8a8fe07b1a3f610654adc41a922615e11d8c791d27714e10fa029b88270e8f24e3
  | 6, 0 => 0xf6790053c040605800000b32d10300037832042b048005a410f0001a1c13878e80f798d03e270004c122d4180806100d800003816848242680016102d00021c33c04040e6073492c0408058ec00400d810481019838542301010015e00010080603024fc0b62802b60f0f0004c010007804010000404070a0a41800028342800000041200000000e64068442e2c0618c00020081408440700172250000c00310d812b7920200c0201625034659d40b09ad3a1f9a65570f863e6a1c07ce099a249b90df55daab54a65d44652156e6bd37de097ebda5256c052e0c4c45861b66c32f72ff791bc1aec1c6ed63e0456766277fb4e521fb900b05d61ba561f6284bc73eb94a49b9e256d6b304acc08aadbb90b4a1fbb1af812507bf5d7b95d4ad6d330498cbcaf56566e50987cd46cbc9cbb439da3bb58509e50d4b00461cdf94eee689e66233634d66e6f30213684343df4d06f48b04ec71cbc74bfa6a4875279aa5d35bd348b6267523234055e80d45beb5897b5ab893467b0cdecbabf4e308aaa52b071b9af52425e8ca043f778aa086c053409b9d1f758aa0462095123525552b92204c7a1232b981736db6246b9b7c758a41d6d9a358051592277523d528bd4044c4eaa27d45846e4f8616762608b5270aa4e63626ad60d42f77db82fb0d06f3da4026333a3c3aab64a866fd4aa71df2c52765ea25048ae68cc419f4a6e1d52cbbcd75267bc0d5005c7da3638d49430c9523b5e59bc7af2405586ce8d5e486f654a566733ee8d50e4aa9ad4773514df0ab94f804a56a534986d60e058e07d6b62d3d1a389494293336298d358979bbcabb0606f03abe1da66b045a7c3f5abe61c6ee4df2fa4aa6fb9b01ba99452c536cdc7b1bc0bbc5cd391d058d4da3017d258f82caf1aafda6cb9bcb79362509562325313f8a3bc006b33983898dc358855c144046d087362529852a96c48f80ae05a6005a4a6b95c83336f1f62dc466b16426877eca1ac1ab0c9e6baaa1b9b62abc34ab96eaaaa45df58ccbfd42f9b335e0e4aa5b0b36d48b9a8b027f8dea3e13542988a628a5686551f62cb6d9830b64848572dd493e85853336152d3299130d4b1b97ad32c4bb84362537eb0083f883d805515f5a85009ec304f4ec0dca4775615b843bc58293baac9296fa45fccaafba6e58d1977f449b81a6f62962ba34356c1d396aed055a5d457bc4f971c6eb9b0525556bc296db98b336f337b62a4a849e256704ac1623b6e5f481e3404bc78afb1e0916e983504f8585977a449b001611c6f9e6dd6c045cc1b58774b0cbc96aacdb0b66d7b4a92bcd1afc362b1b0dbe6306e4862bbf773b0b5b99ca4d26de49884d30ad48f55764a0e97a1cc87f8c6e0256d15190462a9bc435e925ec5bc8252a2aa60
  | 5, 0 => 0x2343a126888cce170684800110a810120927000040000855083223020ba0487bf8280009008300b0200ce0047abf8901604a001e0700078000217000ae0216058ae210a93ce0010f8380e01000142a731c0948603048002e0000a451c6a06888940903a980a0d084780095008041876073ed3c200ea30f673fc03367217303c8b83b58a9cd56aa655b4f10cedb84c740e3565bce14c8b7450774c2beaae00db05854645a31e8e2649eff53bb1d0da907b6665801dc541d8c97009e19395789a8ca4a0df448e410954e2c7cb9633fc116e023d4895ad52a6bfeb4dafe842ec1d4e154da2c62a8c68b69b5acfe6ccb4f512e16e75be5d196ec2be9b54e2b58267c7a42ac5bad6a6daa45289452c84d05937412a937d3452a556a66fa921a61055f854c83c2c2ec20f5e5b8bc2a9c1e820f3b9331c2a094279befa3b9fb61c2ca91ff184c4474d902e01ff00653ecd3a5ad1a1e7ea2297f5494a320e8ccf79b5ae64ea8cade4b53514c336bc4a882c4656c02adfde9483c7d8f29c8e147920df7d32d4e4ecad6a4a5a41d9098510287c7253a0472c53e0e204f8513565ad08d4a661a44f51c1eb0a4fa9542433c9494217465b6e12a9d81360ef20b9d153a09902d311079d85b78a919f504266d32d8196cb0b1d0ba37fd6994fe812225b27a0d52dbcfe7d1c531cd6b46b017188a445cc114909772effb036cbdae49bea50b682954896bc16e6cd3e295342ec8b665039e859ae0ce29718abaa36a430e614a5b837d411c3aea4b738df6725d241e75636593a27fd91489221056b460e33a55e72734df3a03281a2012a6ab47d669f4dabf272cff5352a009201150107856fc00f69098152080410cae46a64f225a9132934651a3090b106bbea79105d536b9a85bc89ab30a6d194439599b651fe7d50467f57dad9c54f25ba468ce82dac967ce9512a9d1d2b32716ff7da8c0346b04a753e42b52630eb0b6a48b4c7fd794ac90930ff8685a73f9f47b6425a905c8b7e0816a508a658c053e2d4b40ff4d0dbea294dfe9f166805a00ccf6d729077c422115584da94fe
  | 4, 0 => 0x4ba4c8da212400259cd03261831b0000b832a903290e005906b78e0a001408100033a150fd722838476d0346a644243eda605f407440da38e26aa36003585f6c72607d6c2e52677521a4cf732176fe76db440442314478641a602d5c4940ea3c2492cf6a295c3f6b2645276cdc468856fd581b40126a2a6e5f330360c36c46641376b34327650d3b274054443146da7497612b50864e8e582d769568216c834e2d582560eb5d0d52bd6c3f54676a8432f8307464f858d250db5cf84047650354bd6ad460db5cd85686592b46126a284278449068c3644358eb761b729740374290465464836cae6d0f601b4088330d58035cae5d0340e268ec
  | 3, 0 => 0xc05e05
  | _, _ => 0
def p10and014Meta : Nat := 0x200000020002600800100025418780298072a504002580675292200c8025e74900028006b09c6000080010000000000000000000000000000000000000
def p10and014Pos : Nat → Bits
  | 0 => 0xffffff801ffffffffffe007fc07ff3ff87ff87
  | 1 => 0xf8007fffffc03ff001fffffff8718c71fe31ff
  | 2 => 0x7fffffffffffffffffffff81ff81ffffff
  | 3 => 0xffff80001fffc00001ffff803ffe0ffe07c1f8
  | 4 => 0x1ffffffffe0000003ffff00007fe00
  | 5 => 0xffffffffe0000000000000003ffffffff80000
  | _ => 0
def p10and014Neg : Nat → Bits
  | 0 => 0xda6ea58605d2d4b6aa960c6e4036b1b782d783
  | 1 => 0x68a26aaaab703d5061aab4bab8718470de30dd
  | 2 => 0x1445354d2a56a6b4d4d59551b815b816d6b6e
  | 3 => 0x758f00181cf98c0189f1ee062dda0eda07c1f0
  | 4 => 0x460860609f3e3f8df18070183effe00047bc40
  | 5 => 0x87f07c7f0000300e00018060376dff6df00000
  | _ => 0
def p10and014First : List Decor := atlasFirst p10and014Pos p10and014Neg 1 2 1 4
def p10and014Atlas : Atlas := ⟨9,p10and014First, (repeated64 0xfaa0eac0a0a0c080), atlasCount p10and014Meta, atlasRecords p10and014Words p10and014Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and014Words p10and014Meta false⟩
def p10and015Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x1d2860000060172d500f01a0062081471401161b23171f674f93278b972b0f5f63da8f777f4b731307333f6f0b574783873b9bb67b6b035b9f532f3743
  | 7, 0 => 0x400d6201d3929e00d800d0d1180c20014260c09a58004b80001f8f3d1a86787c69c981f4c06885ce907a2c5f72348ad9145aada42653a3d1a64883728822da69944dd267494f2245cd0736754bd006813106688b4499861f3a75f0fd1080ea14c96007d106a22f4c9dee6a0d46892f801f66a0d047b8d891e66a0d1a23d44a264a2d929d2ad225e8fc7197e1f1a41a6494dc6c1cda7224a400c7c2c8356987368da6410f35e07c6876d2b129688fd30f86193a9907320c998454401fe6d105
  | 6, 0 => 0x22384480480104f4000261a025d8559dda22c4e0a7a97a0ba73fd442db3b623b7a86c588c9d394761a3f53b13138923464690daa2c05a3289b77495131658446e5931336224e044649a941652a74b
  | 5, 0 => 0x1432979d05ac4a7a15378d06
  | _, _ => 0
def p10and015Meta : Nat := 0x2000000200026008001a002a39878010002b98e3c0048008c661c0008000c0000000000000000000000000000000000000000000000000000000000000
def p10and015Pos : Nat → Bits
  | 0 => 0xff007ffe007fc03ffff007fc07ffffefc21f0f
  | 1 => 0x1fff81ffffffffc00fffffff8638c711ffe3ff
  | 2 => 0x1ffffe00007ffffffffffffff83ff81e03ffff
  | 3 => 0xffffffffff8000000ffff803ffc0fffffc03f0
  | 4 => 0x1ffffffffffffffff0000003ffff001ffffc00
  | 5 => 0xe00000000000000000000003ffffffe0000000
  | _ => 0
def p10and015Neg : Nat → Bits
  | 0 => 0xaf0016961a32c21b54b0c3e402db5b67c20f0b
  | 1 => 0x85e581aacaf55a410d564dab8638c700ef61bd
  | 2 => 0x126aaa002059acac6e6b9651b82df81a01b6de
  | 3 => 0xdbb34d4d730004064b8de062dd40adbf7403e0
  | 4 => 0x1cdc71f1bc6e3737800100836ff6001dbbd800
  | 5 => 0xe00181c07038380c0e0703f7bff6c0210088
  | _ => 0
def p10and015First : List Decor := atlasFirst p10and015Pos p10and015Neg 1 2 1 5
def p10and015Atlas : Atlas := ⟨9,p10and015First, (repeated64 0xfaa0aa00ece0c080), atlasCount p10and015Meta, atlasRecords p10and015Words p10and015Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and015Words p10and015Meta false⟩
def p10and045Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x48e02420531333e60f439b1f3f23973b67375b6b4b03
  | 7, 0 => 0x44905ee00200714ee97a1aee8d05a6e852a4e8298215157ba8869b25ee89b19fe811927c48d1a8898525ccf8111bee8911cc48d01cc96db9cc651b956e
  | 6, 0 => 0xe0104000008001a79195cd72f92203d7bb7436e7ef016a1b60fa16a25b6ff447b0b63e7f5020d935b8fe44d78b53789bcc888fb13798a947907
  | 5, 0 => 0x58b6c5ea2e
  | _, _ => 0
def p10and045Meta : Nat := 0x20000002000250080007001229470005800f94a3400440074451a000200060000000000000000000000000000000000000000000000000000000000000
def p10and045Pos : Nat → Bits
  | 0 => 0x803e01fffe007f80ffff00ff3fe1ffc3f08fc7
  | 1 => 0xfffffe01ffffffff003fffffcc7e38fc7ff0ff
  | 2 => 0xfffffffe00007ffffffffffff07fc0ff80ffff
  | 3 => 0x3fffffffff8000003fff00ff87ff07ff00f8
  | 4 => 0x3fffffffffffffffc00000fff80007ffff00
  | 5 => 0xffc000000000000000000000fffffff8000000
  | _ => 0
def p10and045Neg : Nat → Bits
  | 0 => 0x861e0096961a65886d4b18f915e0dbc1f08bc3
  | 1 => 0xaa4a9601aacaaaa90415496a4c2a38583bb05d
  | 2 => 0x54a52baa00205352b1a6b294b055c0ae805dae
  | 3 => 0x1837cd4d4d7300101938fc18ea876d07dd00f0
  | 4 => 0x6039f1f1f1bc7c7cde002020fff800076eee00
  | 5 => 0x7f01818181c06060e000c0c0ff7fb6f0080800
  | _ => 0
def p10and045First : List Decor := atlasFirst p10and045Pos p10and045Neg 4 2 4 5
def p10and045Atlas : Atlas := ⟨9,p10and045First, (repeated64 0xeac0eac0ece0c080), atlasCount p10and045Meta, atlasRecords p10and045Words p10and045Meta 9 6 false, (fun _ _ => 0), atlasLocate p10and045Words p10and045Meta false⟩
def p10na004Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0xd100013bc009bdbc3534369d3cbe7efb397df5b4bd723bb
  | 7, 0 => 0x1a220340000116c9a2df05852d0ec6b85a6147b18ec7c41a8b8109b6175b106c9a0596c73b1be1
  | 6, 0 => 0x50101025ad3134cded6d67db935aac66321ab161aac04d67a92c909a0
  | 5, 0 => 0x1000080000256a773965333cb35e358406355354
  | 4, 0 => 0xa52a1d52
  | 3, 0 => 0x62
  | _, _ => 0
def p10na004Meta : Nat := 0x20000002000250080009001229470004800990a340020003c841800140014220a000200030883800080008000000000000000000000000000000000000
def p10na004Pos : Nat → Bits
  | 0 => 0xfffe007f00fffffffff801ff3e3f9ffc0fffc7
  | 1 => 0x7fffffff01fff001ffffffd1c7e38ff1f8ff
  | 2 => 0x7ffffffffe03ffffffffffe1f87c0ffe1fff
  | 3 => 0xff80007ffffffc0001fffe00fe007ff07fe0f8
  | 4 => 0x7ffffffffffe000000ffff80007fff00
  | 5 => 0xffffff800000000000000000ffffffff800000
  | _ => 0
def p10na004Neg : Nat → Bits
  | 0 => 0x6e96181700162cb6aa5831b9061b8dbc06ebc3
  | 1 => 0xa22aaaad4b01555060aad2ea50c5a385b1785d
  | 2 => 0x444d534a95aa026b4d356554a1685c0ada15ae
  | 3 => 0x8f006073e6cd980189c7b818fa0076d06fa0f0
  | 4 => 0x801827cf8f1e38df001c060fff680007dde00
  | 5 => 0xf071fc00c081000e00060180fdbf7b6f000000
  | _ => 0
def p10na004First : List Decor := atlasFirst p10na004Pos p10na004Neg 4 0 0 4
def p10na004Atlas : Atlas := ⟨9,p10na004First, (repeated64 0xeae8eac0e8a0c080), atlasCount p10na004Meta, atlasRecords p10na004Words p10na004Meta 9 6 false, (fun _ _ => 0), atlasLocate p10na004Words p10na004Meta false⟩
def p10na005Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x4268c5002a502e6588009383235f117b5b43734f772b8f577f4b538b2f2797479f879b
  | 7, 0 => 0x363178c9da8501994c202940c5d0d10c02481c6153ea8bc2897854e98478160447cc204b990e18181063f091c2749a24a755800649785625f0992e78549c0374991614019d0bf08508bf4855526a2bc0e717c55e01981620e7c0275163d015493c1f0d7c31e0b3dc65707c44f694fc238e39a69837c41e0e015274f945e896
  | 6, 0 => 0xd60515003a43961851000031e3f5bc7b50398d54c56e83ce14e35ad15dbd2cc5f1722cf4853875a825755af2ef66c6d61b5a709c54e69a6f92d62755a2782466826f52f1591b6d83b1decd1bdbc89d6a54e2926f
  | 5, 0 => 0x11800000a1e252129a7c13e7b14d2a6039018bf449
  | _, _ => 0
def p10na005Meta : Nat := 0x2000000200025008001000193147000d801e98c38004400a4861a001a00140000000000000000000000000000000000000000000000000000000000000
def p10na005Pos : Nat → Bits
  | 0 => 0xffff01fff003f00ffff007fd1c7f1ffefc47c7
  | 1 => 0x7fffe03fffffff003fffffee38fe38f1ff8ff
  | 2 => 0x7fffffc0003ffffffffffff03f0fc0fe07fff
  | 3 => 0xf81ffffffffc000003fff803fc00fff1ff80f8
  | 4 => 0x1ffffffffffffffc000003ffff0001ffff00
  | 5 => 0xffe000000000000000000003fffffffe000000
  | _ => 0
def p10na005Neg : Nat → Bits
  | 0 => 0xe96f002cb0d0b086d4b0c3e40c370db67c43c3
  | 1 => 0x22a516015655569041564da8618b638a0dd85d
  | 2 => 0x44d2ab5401026b2b1a6b965302d0bc0da02dae
  | 3 => 0xf01bcd9a6b980101938de063b400d6d1f680f0
  | 4 => 0x801cf1e38de38dcde0010083df6d0001db7600
  | 5 => 0x70081000e000e0e000e0703fbfefb6e000000
  | _ => 0
def p10na005First : List Decor := atlasFirst p10na005Pos p10na005Neg 5 0 0 5
def p10na005Atlas : Atlas := ⟨9,p10na005First, (repeated64 0xeee8ea80ece0c080), atlasCount p10na005Meta, atlasRecords p10na005Words p10na005Meta 9 6 false, (fun _ _ => 0), atlasLocate p10na005Words p10na005Meta false⟩
def p10or103Words : Nat → Nat → Nat
  | 9, 0 => 0x0
  | 8, 0 => 0x3117028340014383e32f237fcbefb78febb373872b77cfe7c3bb8bc727bf7b
  | 7, 0 => 0x320c2d01ae00250f718a18b980a4109e0a6948e265149c5200b7e0e7487a52512990a2099d05d62945e650a251e857a32914763a407990df87
  | 6, 0 => 0x8804c571e5b94ddb4cdf3e7af3df9
  | 5, 0 => 0xdfa959d9909ee
  | _, _ => 0
def p10or103Meta : Nat := 0x2000000200025008000b001829470006800e0ca340010002063140004000a0000000000000000000000000000000000000000000000000000000000000
def p10or103Pos : Nat → Bits
  | 0 => 0xe03e1ffc01e0ff807c03fc001f383ff8fc58cc
  | 1 => 0xffffe0ffffff00007ffffffc603fc71f1fe0ff
  | 2 => 0xffffff0001ffffffffffffff83c0f81fe07fff
  | 3 => 0x3ffffffe0000007ffc0003fc00ffe1ff80f0
  | 4 => 0x3fffffffffffff80000003ffff0001ffff00
  | 5 => 0xffc000000000000000000003fffffffe000000
  | _ => 0
def p10or103Neg : Nat → Bits
  | 0 => 0xe61e0b2c68e8da851c63e4180f381b787c58cc
  | 1 => 0x2a4aa0552b2908082525a9a8201b470a0de055
  | 2 => 0x54a44500805263234aca52518140b815a00daa
  | 3 => 0x1837769bcc10321273f06063f400eda1f684f0
  | 4 => 0x3998e2f19cbc5c00808082dead0001db7600
  | 5 => 0x9f0000030000c060030303037bf6f6de000000
  | _ => 0
def p10or103First : List Decor := atlasFirst p10or103Pos p10or103Neg 0 3 0 3
def p10or103Atlas : Atlas := ⟨9,p10or103First, (repeated64 0xfefceac0ecf0c0c0), atlasCount p10or103Meta, atlasRecords p10or103Words p10or103Meta 9 6 false, (fun _ _ => 0), atlasLocate p10or103Words p10or103Meta false⟩
def pan001Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0xc60050c64c100031b00040000bcbd38f17ebefc7df9bdbc3671faf876f9fcf93573f8353e35b97a78bd70e375fe7
  | 8, 0 => 0x183c0400149d0090f00cfa290203000e5053320c021b8b809105d198c8c51da95d25c052dc001421100121848058023800064160e4111c9403258bc921d000082c0800000163000820e8f80201418400a0040200028202232048d8242e630c0013e524c7b8ca7a1c970dde1bbcda70a9b0dc66a4da6e893605dae519593b6db76243a7c391aaf6594aeb6c3890ced01261c69366c142567ced29529872645ec4cb8064ad26725cd1ec34dac934dd61cbd59b4146729473d177f0f1a66944d19e21871f1d2eb4d985684ef32842c68ba322935a6eb34dd69a54a46843d2879bb32e566cb4d8f71a942766cf8ac36f972615d8e4698938aef09de0bd887a38d57e241469656aadf7636cd3879f10c70d26ebe56a502d77a7cd27cf6fa9267a80ec49580250035c6626dd49a93b59d6ed1859b1526826c9b9dd3284e525e85bd562586e30a263a1c39b04f429a65bbdd4bbb2b6e945c5d97b1cf45936a518b9f0c93829c93d8b4facef51ec2d29e4ba8df169ca34c593acd35234fb7d1a73b4e20be188c37190d3464c4c68989091a41d60d38da50b3e11fc234c3a315372234739c19b194a225ca4f8da1251a6e2edbd8a32bae375babd1908900e30ce61a7d47b3f3b65a6f469761872b15367ccc28d153621ecdc69ca3054209761b5c37b393b228c636de7f00df79ce1acc3932cdf0e846bf1a7b333f09161b2c3970d4c7694fbd90a72b4a624cd8d5d718342526cb96c3973acf0d26349939b334221aeeab468db6973e94853824a1cf68235023c3a32ec55a348ab54a5053e0a34637d5a302830e56b528aa518933d3eebd98a30ed3565c93d979316ef20ae1d18ea3114661be93bca
  | 7, 0 => 0x2927b9828699011d4790804000785d920bc1c298a3c0381dc885000202488101c0c4e3c1822101004200c501400e004f41048108864070c380832a408f0d4046000089370502470207408000c0001e02574a61ced6a03f63c5f7687dfe0e93c3290c77e2913e9671a59c66067aadd89071c3d06aba3908be40652d1aeaaa7b753eaaa3b59e86c2d925a6aaa39c5e0a037b59a68863b167c8aa6279c45f71bcde0a57017e98be2f92690427fa49fe71a401926fe7e00cb69c49aaa981aa4b58be9c6717e649f6787de9018f3f5c49f61a751eaba69a1b440761fd065f652728e00710c0a6b473ab5d30ea3910a64070c21be887a1019e9d71aa8a63c76ad506df75bad069da3b05e8d076c21b6c57b1a126fba5250a68e7f910deb5700c25e42a505290006f0c1be96a5408ae8e74358a64949876000ba3a291e5f63aae8e87a0155d211a43053e309c1b0dea7923653e7829a7294a5802668e8275aad1edf7a4351e9d65aae8eeb9a05dd6aaa5035be8761aade0936daaa928799805a69675bce48f4a4bae46c19a14de4a77b2c9c2b578036950c2ba70de0e9810926306db59cac5782a24671499e18c9c7a099ba2374ae694c277c3de8536d2d248c1973f5aead7a16de8d9a6aca802f49a58a659749fd390a2a3cdb6ad7fa65ba6129bf562a576045d8b97a1cdfe566e35a88939c14e95086faaa94b5a52a29601792d68e062b901de60a420962716187cbe8e97911ff0871aae940175ab6686c651014aad7a169f2b57a2e1c0fd29862970ca3b1dc69da22825c302da39ac9c9a099b49c782d5d2907008e9adda52e8ae49a2095c06178408b640
  | 6, 0 => 0x4c000900151c0008a8181574400091002704150022631e1d0b0c0c061a06841c180c05260004000002010000269c001303018e2c0232000319081a00a911030082000200ec2b6dbfec63e47dfbac1582c3e1f2d0f2acf8ac31735561a9b7f4226d3ef44fd1106da0a80e9ad6279d9a6b15a06dc3c7e16d00f764a8e2ecada0ccdb8bb721afd0ecccab92a6d0af1df56bd78bb809f8d6e57d6f04697332b46d74b8cf69b42b9d69a4aa9cabc76d82b7ccbd7deacccbe1e6d2edc9b848550255dfec9c36b86b556d276a35352fe4d2b84fbed26d90f563ec65b8649465c7c16d81f86cf8ccec60bbcff4571573ec86a96cb8212f9d9dd0f8dcbe7d6f25d16fdd686e246c8cbe2ab889d11dd3d0f5acea656d5a6d7bf5d0f865e98b55d8f2dcb765e82291acbe2c9a7df409f26cb857eed26d6ea9d6af9be27df5d66e7edd9b6e9ecbc1c6ccf5b7cfe16d3ce5d2f8d038356dcda9dcec6b6e78e67ddddbc665afaca663aa86ee7da6d2f8b7f83df01e6d5f55c335735035d6d2b82eefc93f8ee48cdfac9aacecd9b7926dd4fbd069b8e9c1239dbdd2a6b7f896
  | 5, 0 => 0x6e41409407982112802cd044040390a3d46488c4aa34ea339867c0c4b562f6333714891ac8e344f09033f917c4a6f08485e37634e28538c3410519d4e8ba3973993535e512434633da3ac974e2b4fa434303a5f51323438334f978e39823418374f4228
  | 4, 0 => 0xba1
  | _, _ => 0
def pan001Meta : Nat := 0x400000040004c01000240042930f00560113424900270073a1040011402a8c82000240056130c000100010000000000000000000000000000000000000000000000000
def pan001Pos : Nat → Bits
  | 0 => 0x1fffe00fc07f801fe01fe01fff089f3f1718c7
  | 1 => 0xfffffffffffffffffffffffff00fffffffffff
  | 2 => 0xe01fffffff80001ffffffffffff0e1c3f81fff
  | 3 => 0xffe0000fffffffe0001fffe00fff01fc1fe0f8
  | 4 => 0xfffffffffffe000000ffffe001fff00
  | 5 => 0xfffffff000000000000000000fffffffe00000
  | _ => 0
def pan001Neg : Nat → Bits
  | 0 => 0x19796187e06586996319631f9f088f1f1718c3
  | 1 => 0x62a2aa91458ab2a2a922a92aa003366d636b5d
  | 2 => 0xa81cd52aaaa0081cd65cd6554770c182b815ae
  | 3 => 0xdcc8060cf3735cc8041f1f818bbd01f41da0f0
  | 4 => 0x1010180f3c7c6f1f1f8804060ddefa001ede00
  | 5 => 0x1f1f1fc000407010181018180eeffdfbc00000
  | _ => 0
def pan001First : List Decor := atlasFirst pan001Pos pan001Neg 0 0 0 1
def pan001Atlas : Atlas := ⟨10,pan001First, (repeated64 0xfcc8c8c0ccc0c080), atlasCount pan001Meta, atlasRecords pan001Words pan001Meta 10 6 false, (fun _ _ => 0), atlasLocate pan001Words pan001Meta false⟩
def pan004Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0x78d0000000700e14b235b4357b36ec33f17075fd32b372fdf53cfbf1f4f27470faf
  | 8, 0 => 0x2100070000460c40ac0760581d274071400d0dc031803f2c00e1c7c148d193a4842310a405b4b6c0c14a8fc003428082806203000903c00080010542c372c7024a0541c380401ec2024083e3800bc00069074244c28aa5c1830237421aa055a141bb96995bf3913c9f393aa8418be5f368988aa8955a37627c29426bcca738d224f2a16295724da14ea0429485f50bf4973cb66a15c8f3872e5ca9551a398d3e359854a8569352159a5397f18d01a707a582af7b26958893e6157b50473953294f9319fc28d128518d35273a1648b667e5bc6a1216f3951e5d0a1167096dce4c12f885d8953da7891046af8f8a050970e9517ce2944a50614c6eda4c0259685525a8e735fc0be6a12e602218e1575fae357a112341a4d886f2999ed759c597329e5d73a089665812e4d97b29eb82b9a94a2ca24ca7b1a4d817cded667d8ff32edc5cc855a5468bd21487b120cd8d4616821964581eae5416f9654aa52c4d8258da6c29d29169ca496f91bd0737b369a2a531670980e959831e5c57b65eb6235a0c8a55a349931c9a256be0d225cc87061d8b73853645006be2f659cc9b9933e24227588e56fc21d097618799549e988de60c95dcdef6a0095a58d617f3950224197be4d2a13dbcd7b4a24b910e0d79330942276684271cc9e57b620d1695087368d9873852635491165584fce1472182843912a56a85020cea2da1517b221d5988a3462989a738d588f05f94bf983a284a25c2572
  | 7, 0 => 0x36281c1f01033ad00000010001bfd201055c3b2001052e001603002632061a120e00310001cf02009310180200000b13440f160f1102966a1600161266062f601e2306043c010e3500052207230004985833989b438d8b86d22cc36837953c4ca455c3d59e66d1043a40bbc02649cb004c81ab4e29a71d4f646a65d14dea54f4f4089f37c1d5a2c6cf41b6dadd23aa71b613ca7a693d3ea955ef0aa7fcbca2859f31109fa39e5280640d0e4f061cc413e1b7c3288864a64e4799d21006f9c72c815654c10a1ca20bb0f69a73948d24f8e51c7a91b0c33a9c7b34d6d2638d801951932fd2546ee4af8db7d101975e0e3cb915b04cd2703d285c70132be629412f4e5982ace1a5c016c3f4991fbc2bda810f636986542a3298ab1b4c6bad94e71d0ad0a4d9472bd2de78def432954e4c3f6580d47dea52e348de54fb018f5b2b5336a05d34b4ca533b2f6a55152c40a6774292a64d738407a0e531a294990b56724bd1d2e60a940aa98393e13e55194b6f8558bb02e6040f4457a3730dea700d2c839c22ca26e71b0b0ca857b35f85edd8e4a99a8f3a3c2548b2d03681340596963d40ca950e4ab11e68d38bb61ce4fd31c9dedbde983f4c10df353486e8d8f3919e588ce456a531407b2609d2805947c42822610cf0ef8800bd0f5846f476561a6d010dbeb6e4097a0b4e1ba5806833a85744f932952f3f6f7800b2d35863c7fcb71e338ce9e9ed40da69bd32c79e098f0a9
  | 6, 0 => 0x1814a015000a30080523de03140c98000280002030183000004ecf1800020400000803104427538100480850004080c74ffa55557cada266c36e5edf21a392559a60ba4da06d09522252cc6e9abd73ae254c5ec34f6eb452b96acdbe55df943aca4e09b03b554666b9395462c3d321e0929cafd863a0926d2f9f92fa25cf4faca36d0238c4f15c4ea04dc45357dfa739c34e8bd4826d1790406d72cb4fde064c9a39ba520c5f575509d7216f36de94f301620a4ec4b0a2a6b7be5cf501f5a36e422cb43a54e0b7f810d406b9a78563629a6d99f169a419f1555517522ec8d16e1bab25db213ac3fa263aba4e02fa532bc464bae0194e74dea72ccd552f68cc52c44e2739ca6d0a
  | 5, 0 => 0xc2190000127488d97d9c63db24b349459c5526c49b054dda9c83fd6686c9711d4f34c698f89a69acc
  | _, _ => 0
def pan004Meta : Nat := 0x400000040004a01000180034828e005600ff42088027806a1d04000d801b0a71e001000260000000000000000000000000000000000000000000000000000000000000
def pan004Pos : Nat → Bits
  | 0 => 0xff003f03fff003f00ffffe008479ff387e31f8
  | 1 => 0xfffffffc07fffffff001ffff07863fff8ffe3f
  | 2 => 0xfffffffff80003fffffffffff807c3fff03fff
  | 3 => 0x3ffffffffc000001fffffff803c0ffc03f
  | 4 => 0x3ffffffffffffffe0000fffffc00ffffc0
  | 5 => 0xffffc0000000000000000000ffffffff000000
  | _ => 0
def pan004Neg : Nat → Bits
  | 0 => 0xcb0d1f025cb0d0b146db96348438df383e30f8
  | 1 => 0x55554b2c055655555048aa9505822d5b06f61b
  | 2 => 0xa6a9a556a801026a6b1d4d66b80542add01b6d
  | 3 => 0xc030369b366b98020191f1f8ded803c0fb4036
  | 4 => 0xc038e1c38de38f8de000406b6fb400edad80
  | 5 => 0xf8fe0002040e000c0e018180f7f7fbf6000000
  | _ => 0
def pan004First : List Decor := atlasFirst pan004Pos pan004Neg 0 0 0 4
def pan004Atlas : Atlas := ⟨10,pan004First, (repeated64 0xfee8c0c0ece0c000), atlasCount pan004Meta, atlasRecords pan004Words pan004Meta 10 6 false, (fun _ _ => 0), atlasLocate pan004Words pan004Meta false⟩
def pan005Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0x1400d38301200634908700769a002c2432b7fca57bf23ae83d35f931f5b3fafad4f8f370747cfc3b34b172f536fdf0f9f2773
  | 8, 0 => 0x25600a0403000dc003d800000004464343b00800081e5e37d0a1f00875b61f040000024b1848b05e298444201000d6d0719686016820d850caac02028ea01000a81c07081308eb704960032e01650000315968342c001d03e05088304837019d42ceb0002416030584c000c014ec020a050054c00018180a0c000549e0c000500808591102802050480a16002b40c110781ef6010000402051b93c4a030302997c44100c00004201000000400a9a6bf8d38b87f3e840a7db972d4a51771854e95188f455ab38db2ba30f3e34ad09c4f2f060a64acb8e39b70b5e35134e38328d24dbaa489c29813205a2782d2650d2a0e4ce46a06134838a341ca9c891b064dbed87d283353251849c08f9110b74a5c192ce5e868184bf0124361a912395e942868d0b225926e2cd26892f572747cc8913a4f471266bd8711a71a02643b016899ed78e93142a169b6ca0e34b93a2119f261e4ceaccf4f8326324d0cb81651e7d1d26ab5db39a302798438ba19d1d4a84e67c28c5fc6f769a4508dba513266a067c48f258a2b4896dcc839d291a75848c19965372625ecab09d5bc6ca720cc4c9151a4df8e84b27dc610ac25680414c9a03d3a1e447034e931c7f51946bdc0251abb6e64315e009a4ad20be6b78b569d423c4ce3ae3993d0a89a2a24c141b71a25a6e308e832b2a2a750b79d60ad33399ae4aa161452a2d7edabe3a51ecb4a0eb9c47890740367432ad2a50e4589264ca9a850873501e932dba43141348d14e98a405425236b95467b00c1865c416e2178aa749bf0bd82871f0a544694b9c6ec52a1664e0bdb6529260e348b008830c4d364c98bd25f2623524c8308671c74221844d09e27b6f61886dca9d2d8a9386145c68a2cad488967196dba4205921067a0c391069f39621ce956512c2808a7468e8d264f26543a7c759a9428a0cb86d24facb36e4ed23cd85274a3a7511cd68309421d26f2b434fc2dd261cf24c7a11abf3d7c530db8d04ad3e844a4e3179ec23e94c509546b8b139841d283a10c7f22847529c7b12f671ed134e16090f772746c98a23c4f65cb2350166db73289f2e1b54999f32589a4cadaa51b1a71a3100d2650e5b0e4e005d23eb926017a752a24100de4d6edab54991c8170a6db08d6e9f48024c2b29f952049893f1ca8e8316c27214ccc8f7b232a89064c6849540c202920124e9103420c8a1938961294a1a7419fdb991aca459e94686999ab24e92149dc691683518454285652b06425600b9c60390a4280092d62d80936e744c98b99112a01ecd52954f0ac33e56e1ccd8d28df72144b0d23f010a5d4cfc699651cdb8e8b127c8852906308e40f4f03a49f0e549975523b6ca897692fd47b41221e748b05c9d3902217e949a0399d0a098e945d717a94245bccbadb830b2e1e600c29853c6471614d08c560430e22948d221
  | 8, 1 => 0x119b2014d03b8781006900
  | 7, 0 => 0x10358a6a3e34db70131bb7b60480eed66d19a39b6652ea1afd89e093e02a42fa916f9f2ee39c2a43660ea4994dce488a21a406a67b29290e283930aa0f9151e49b492418aaa39956261bca007decf872b3665a1785ad00a6995a5164339172140c8057580169345296cd782d274a8a42458e809234657586948200e26b65657236b45291afa43b67ec093cfe0e3b485be6977395fa742aa41cd3eec780a194d2a065e976f984dcef246360a023fa44e4e0899d36634baa442234d97b0aa30ac7a3b4a6037b69d06ba75374be4380916395d8d0fa90cba2ebdaea47b3590697a65be4ecd9537e990a2ab89e12d9d455e0346bd62900aa039ce182385fa4f6f653fce485735de80ea38bb260594fef5e95c6e22e47a69939e71a89d95e61293edfa654a7f94dfd768a22190c6a3e9d255d6412689c095451ec3f8e4da74d038d621523a21781e246d656148b71a69ed9ea3e16905f019d202c09d544e1c3a3e79cb5d41a56314665366640472335ac663d5f9c12e80335c0a6a2365a7239fd0182a36b4fe14d0736d9c470782eda6094955406249a28e38aa8c6b24f23979ce0eb949d2d0e43a46a28137a420d20e2782c5ace3975be2087925be704c9f5563454a06ae81a15a90db59fa5b8a656e8aa91bacca5d764fa69f502956f72491b07683991e04f705ee98cd56cf5cc257603e8ccd9907d8fa4a002db4c66935248cd386f0c55d7628e990193d6264958ca9261017545ceef72f5be4ee272576995d7b1f6711363de289af9fd74bee8891d4c36f97e9a7471839f5cca3703de7cb4885dca7af65a02724ca38fe0340a4201ae099fdae57346c4b254d160dbe3599a628d9195390920f27499c1d2e8715da50ed70012147171a8a8e61a54929723a43ba7599752e9d0b0a470273119414635158d991ec698e555d96fa43ca99c29d5a0ee046f0aa1504a465202356f825b11ca4540eeac9a03cb7af8e41a904a946d0be03a5336143e8d545ecaf996ad06d99c094ef859819de040a2079bd4e6b31a955d6dd61cd6f5c90e8f587a53a396c7b11527476e810e50a938ee7199656be348b819928ea4a46c5a77e9709674ba80ab1ad9f75289c6137638a7f069a5bca6439fabe03a78e21d3d3f64a31bf234fc8248e2884dd9b6f9212984979f0a21e646d4fe92737303dc4a287c9e7f559951d3e0795e9a96a29f57507517a34635af7115de12485701d0742f3892004482d0e07b9c27e34e39831648ed6ebdcfb58a4336651f9c01a908a9a1f9d457704ae913a4f29280bda3be27cafa41a67c8482061a84b9334688259a55664966ecd2985e8dc9126ec38df9204049ef53f58a441a56929751dc5209851e16a46d826981f725ae016f75535807095d6a914fa46163f82822b9ed34904a688806ea4a44924fa763e5393ebe381ca01c0c5069a1029070
  | 7, 1 => 0xb4381100004059fe0f0042d40072d6e0905a0240e008007a89d5d4041d40c7c80000000508000047a0f4cb224315ec0105dba019fe00007234020b13b051a36400217000064060588702c0609a2b0dc016e4001502c5809e0dc4e520542b80a0207c1000a018050001200404244110f02e104430780c018000213702005760000000a004017481000c0c0862f0080a274387200c000291dc0309404058060001f0246a00000014112902c0042403c1a0000102c090bc2d008940200206c0003800268010c80702cdc004120000603948000290380906c0108c19000d50000905c01014000501c045240000d83003874000080d0041fa3c24bf784954e38bf75501b44e65226241f73389c57e8d7022f827280dee537a4c597a47a229809da35bd05afa460671b46025a74eca42b281bc8b94e7d0607a2274db92575946ea645e68e249d6295909fcd21e3ba3d8e5e3b66449950e30b89bb5a9c0dde8f073555a9ac6b17a028489841e17d9434657afa245e91802070e20cd9936a952d49b75bd206452269b6995d9b82aa4ebd4b78a3d96308a9da89d7589c34670109c44690d680e15956f6755631429008e5ce2a4435a3118c29298fca3576344ea4305e0b82adbe99298d0324f5d01a21d87e704ce30a68599184fb8de09d4a888129914d6125691359c23dadac6a6ba4e7348248bf7e9d56274f36d17a901949ab626647a6a2915d49c7d3f474941a4cdfa5c9
  | 6, 0 => 0x182d46e00166022682d7e01430dc9e00219cc180c069583aff009d402a20c80046014f82cd0072d804400004c3c740300804060a1a1f84823088016c8b1000928f40781036000d061b0001511c0c470302418040280416090107c000d0101806010000004000d33c141f8d870b405051319c124a01da8ce507c32df3af0554805ec3d1a0f14e32aeca5668c799736d454d023eb05db4ef6d17bcc737461d312951199aa1cd4405b4c6343913078d3495b878e45edb44a573d979ed2f55fd01a6d316bd875238939fc7f56120096e6db957b52854415f6810ba01792756697bc702d31cbeb25d985e6f1f8e9c06e3b2b187936c9a91446561a871d30659808f72354814a4302e56c6e3a92c4deb753c608df055994ceb1bb4c856803cd1e6d72170c745a465551e6d2213a25a10fbe5d865109cd58e85c170f1522f941c36e7b5b5fc52347a86e6862182389461d9238c00aded58304e7d4172c2ef7cf3bf432fca53466da98e38501acdf6a38b1df3cf02db492ac5c1a0f8b7459181852220d121e825ef8c062795a81145050e0231c0525d084e467912c4c3b1254c4719149f5df215386769079b908a705d98cd1c7a770156981d19b0ec853c6435355db987f310770f3b967a8d164e799bc62c886dbdf7db216b108e1581adb46a66310d7f737bcd976d725b47fa74593a15fa3cf94ad5243db0ecc302fcca9cf7cdb9051c795399be0459b4b1f12b9b9296a7a7a0645c0526dd5b845b504b4e079400151641a582b329515904378595d54c1faf4c0f17fdb6214c72a457ba6302c127a47b3cd274c5a8e17c775636c196e8c5a9b06e44841e99038d159b4e6a5497c411c5b56ec335352285121965d7df067dc26d3459a9a8ec06da0b6347a6b08e525e9d108944239c64be3d2bcd7cb3513877fa0554940a145978714e2830df34e54e8116522d6bd08646e140ecc735db4a055532be3fd7066a9dba605d99bbd3148715f1c643a9d4b7294d0ce5232d15b4626ee7d16456ed1d7064189b86d34896bc525e2bf2c7434589320acb02d1521525ad4862c03f515e56d8ecd1a8ec0a1b47e6d50116274e30870bb6658a5d874710ae464f14c690205134549d6b11d9a10c1c451460e
  | 5, 0 => 0x662400c12140002800386211d082020002000dd690020801a1c2d2800000280000d2a0688233d7a988ccfe02a63a2d38a8831917aa6bf2e3ba68f14458cebd51528eacdfd2e886153571d3dcc5eed6bd7f678e8ac514a74a2362e3db3cfc628cdc2663bda5d3d84cabd3b52202413450405a4d5431af5cc2a9a85213b9cb15dd2f04243f66298fdcd2e4cb37f0abd854d5d04a2b3d429e904d5ea64144a2e243e8d55a92883f729c9d54cae4018311e101bacc48ee1551511093c983e7ae831429d1e6c8489a9e402b8eb71dd9e58b33c148ea04d94ae6cf
  | 4, 0 => 0x308627a152200c23ab4e804af5bab232fb2e6e4d4b3513ce9f4a2d08c5818ea5434d42956418ad4ea1aa556154ad5201a80
  | 3, 0 => 0x4c29a2686b68deaa
  | 2, 0 => 0x4d
  | _, _ => 0
def pan005Meta : Nat := 0x400000040004c01000260048930f00a301c65249006281222544801a404c4e922004c00ac538e000c00181945000180030461c00040004000000000000000000000000
def pan005Pos : Nat → Bits
  | 0 => 0xfffff801fc07f003f803f802039fe7ff8b8e38
  | 1 => 0xe001fffffffffffffffffffc1c61f8e3ffffff
  | 2 => 0x1fffffff80003ffffffffe07e1f03fc0fff
  | 3 => 0xfffe0001fffffffc0003ffffff801ffc0ff03f
  | 4 => 0x1fffffffffffc0003ffffe0000fffc0
  | 5 => 0xfffffffe0000000000000003fffffffff00000
  | _ => 0
def pan005Neg : Nat → Bits
  | 0 => 0x69ba5868fe04b0d258d258d2018ee36f8b8e38
  | 1 => 0xa288aaaa2c595654aa54aa540c2168e1b1b6db
  | 2 => 0x511354d56ac0103359b359ae0561702dc0b6d
  | 3 => 0xd63c01819b366b9a0103c7e376801db40ed036
  | 4 => 0x18200601e3c78de3c7e20103bbfba0000f6d80
  | 5 => 0x1fc1c7f000000e0006000601df7ddedb600000
  | _ => 0
def pan005First : List Decor := atlasFirst pan005Pos pan005Neg 0 0 0 5
def pan005Atlas : Atlas := ⟨10,pan005First, (repeated64 0xfee8eac0ccc0c000), atlasCount pan005Meta, atlasRecords pan005Words pan005Meta 10 6 false, (fun _ _ => 0), atlasLocate pan005Words pan005Meta false⟩
def pna045Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0x112870c018a00000d4b431f334f531337e9572b0f233f2f1707273b0b03475f1b5b
  | 8, 0 => 0x1540040296a1ac3a00a485850b1649c4063d20020e40d0915104550a000080a008dca22e89018a8298a85800020000026512326c2a020000ea86d620000e0d003a44a13280840649038100c010681434020d00400090080006000103802004e800181b1fbb43a0041000000d0080400115600401340906c00000a80002080d800e853000003603001e006010b00a492933472574ac7281f91d318d1254115a262805224c615c9ece0aca0eba6a5f622fda0f62b4c3d29531ed70d25ed47b0254793128ac74aa4c0a0a62d8a4822d42f9a34c74e25c795121628d362518b146e58d1a1442f8cbd12acc3c11ec5d2c7491fc79738bcb94483a174b6353276215725aa4ea119614e8f2244c8d560e27d3057621a89377d16364855a44a8f362e57481fc37d5e93793322f88915d2f74ca8b21732607a2de1d121941c574a24b2790df17873dd34a6c65cc972a2d5955c7d5954e0c58920ad11b55f41748a8317d622e68b20bea8f164f289120d62d949b803124ce8b34bc02fe29a39528868911ded39724acb7ddca669548735872656a2fb1d2113d8972298df52069635791588729111fcf8349ef7931e35483cc6a87d003e50ea5f5474d4124971654d8b123482f91f468d49f6e7cddec2151e5c487a6441749e5cd95221411f1a5c12fb5e977d4e3c483024c9a2825458318961914a5c8235e2e42d3c751791caea06a0ba01ad60d574a4bf29749f4a15962c1959654e2fa1d3302924d88d2c4758d024498b18ae5898e9327ade92ca08e549854e34585add2593145ae275deca8531ecc7b89d369358a789821d2374b9eee834dd2698be358169c2e52990a65852c4f191220cba2b65327d08876250e2ce2f9452c7d549a3a4b45ee2f4c2e47d3a4e583062d707123e38f464ca12b21581738965851a44e9115e4f983c8b789364c181460c20cc8af213322431f94b338de262785087a6854a1760f904ec85ce556259df44850236595ca0692ebe5558b2e3c381242d291365d6813ded89321d3785546a527d8bf1934a366
  | 7, 0 => 0x2c8021b4eca5d0040d99444084d424003168283490f4e06ca4780cb000a830010c100c00000c040000240424600c00008c080c4814244410280802ac3c1c28c80ed03418000298e3982d606457c8e29045743ca48d96a0ca93244cbc1bcc091411fe456da0270a8982dd76f07228e60dd6733a6136741b63807a70128ea79824a0092603920045721e6884aa59162007a429db845a60d69877682169a3ea4b5df29f7e2d68e1ba4941be457428dc8cea51e63e3c4ca59fe5096375b6458850dbef89423660e6a6899a0a1a6bc9bb049c476584e7253690f3a3b0e18927212a954da425e403557916600790375be709811a9825a69b694ce564d5f110903924141a620e90fc6e850beb7a52fdb86ba59e5a0537a4427110943f6940279ada884ea651e70d979b6a70dba3b0294174c8128eba682c95ef853be15e516a3d5d04a8c9ee8f498509a0f2417010aeb7782d640256da9d33567a0c2909da02ca1b4457a9e9a1a9c28232ce5b812952570051fef5a79c270bb5dc6e5870a650648fd2f85a8e48a60b1e0b2a622cbed89c4ea709b7c0c1a65b64511e06f68549fd0ea6031331ba394232f57804a50144cc9204489621a58c19032a0679980e9987988201905f824b1a0897c2e68f51a491650d9841c258268c8c9c8f29606a7098a648e407757942265f518b68e456bbe28e51a69c298d5a7915c86d6297dc817
  | 6, 0 => 0xd08201972001604b4f500401a02d0009894831b1040f74f45af4886cfb3dbb34c4e5d3fb71d4c42584efa12f1845145c78264264a6d6daf5f6dd7b3fbb664425a6cd3b34555510ba71dfa00644ef7844c6c6453540145bbfa94341efb8eb34f6446c7b3431a5a32a31d412d5156ab1db76ef45a6d37bf1d4878434ffb90fb4bdfb3fa20af1d6dbb517b80a78034561afa0f
  | 5, 0 => 0x63f001dccb69534b884434a230d19482a429da6923c8b3c84e44d237
  | _, _ => 0
def pna045Meta : Nat := 0x400000040004a010001a0032928e007e015742490023006199040007400f8861a000e001e0000000000000000000000000000000000000000000000000000000000000
def pna045Pos : Nat → Bits
  | 0 => 0x1fff03fff003f00ffffc01ff8478ff8efc47c7
  | 1 => 0xfffffc07fffffff003ffffff07871fff1ff8ff
  | 2 => 0xfffffff80003fffffffffffff807e1ffe07fff
  | 3 => 0xe01ffffffffc000003fffe00fff801f1ff80f8
  | 4 => 0x1ffffffffffffffc000000fffffe01ffff00
  | 5 => 0xffe000000000000000000000fffffffe000000
  | _ => 0
def pna045Neg : Nat → Bits
  | 0 => 0x196f025cb0d0b086d72c30f984386f867c43c3
  | 1 => 0x6aa52c05565556904155936a058316ba0dd85d
  | 2 => 0xb4d256a801026b2b1a9ae594b805a15da02dae
  | 3 => 0xd81b9b366b98010193e37818ded801e1f680f0
  | 4 => 0x1ce1c38de38dcde00040206b6eda01db7600
  | 5 => 0x1f0002040e000e0e030381c0f7f7fdfe000000
  | _ => 0
def pna045First : List Decor := atlasFirst pna045Pos pna045Neg 5 0 4 5
def pna045Atlas : Atlas := ⟨10,pna045First, (repeated64 0xfee8c080ece0c080), atlasCount pna045Meta, atlasRecords pna045Words pna045Meta 10 6 false, (fun _ _ => 0), atlasLocate pna045Words pna045Meta false⟩
def por101Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0xa0010dd21a00949a0023026d3020d7dfcbcf1f8397e70ec3e3a753d33757933f8fc7af176f5f9b87675bdbebef8b9f
  | 8, 0 => 0x3c68b1cf6c616338540051018219838038882c0e2682800480d81498fd1385c14035b8d8723d412046214778148e2c1a13002db668107a071303802e115008040001808222d008048812140040203010040c000002c2e100c00c0000000196600000008207072502e8e2a038000733004000005002ae030c004000289024740b000282800048000245008342c0c0180402032000006320382884000080000069b2f367a4c13d964a9342064cf09d897169f2d168a5517b3d421e940b1ca2f96ca3694e4b9561185772666a0d2a52f463e003b58c6ec0dd118e715cba314536086c3d935bb1446e6c613d86d9d36250e4bf87612b265a5e3b99d439eed65ec131c649b14a6e8cd194b72ace7466ceb3d849b88f611eab7c1890d2e19ecea3d271933e462c134d8973326326c925d88f331a0d0e8d2962f94c65dbec528789351632668b1d8a30b362e6c44f8b49aead4a4cdcfcd931d4605f2bb78ca308ad562cb4d9c4ca2f639143d0c766bc572a4c5a6d8933ae6322c1cf9c7b133e15064c6882f8cdf1e9c3c6909b22cd35fcccce065b0db6246320cfa30f1a311e7c6977e1b2706948bad856b93e3624acd9477b1463a34015c671b14a21dc6469b7b014e2e8433acb41a3162a9cd3b034792ed0d0cdd19c6f2b260e7caa0d84dba7f61fc6a2cc2f0ae6553ec45847b10d3068cf4a1b779ab360aec3d97678ef45e9c921d8a5254601bedd3868d08c3622c81691a134f67dc6f521b47a336063d03b9d9315363e34f44997a36db2e463d18b8d2c56524ce3ad1673c8b61aa9cd8495b8f60648daed8a516db1e845b5cb73b14a01fc8c69f568c87329449ed8779346465c6bd9b4702fd359e4b257719a4b62249294b698e8b4a2c44fa07a08fe6a5c3b7ce1a97011e848d3819fc0e6369c2b5c77b211a51fd0074b2db1167ceec528f6518f1364cbd2868d15466dec23d85772b462684e49858427164e9e3c79a8d1f3e492e6b1579b3f364e8c83b8d39b14e46349b6caa10ad729a6dc7957a293f468c427dea30c83328ca3d036b2b4a518e3a4dd43aa8749aec2fd8978c932d8e5d28593b94a688ec3d83a32536162c7d39c7b29424a10db5c617b0cb469484792a526ce5e25038d463a25f61b634b9c7a209f34bee23cc4592ca562c04981a3062b619e727dc32a52b0446c46826b9d1e19167d28e699d4a29eabb0c9
  | 7, 0 => 0xd8048f000200221629000e01000e0181000808068c00c9802204e040446509888085b0396c5600170381e5e08cbc0c0b0004c784d00248d02c2280474d105058c90e001341000000ec962a008840003001617a03000992a00058acba0101800320203820002d022702c0922830122e004dc06051e86004030e8900b46000c00a052b0100400001d5df4c538519f4c4f20a1c7ba61edbc7367d66982d80d2e1cb88f4f1e47a7fac58472438b5b6d68b22e1cf0a2061f13091bf64a55a52fe8c6c8354a80f7a21b22cd943d3250be6918a0ccc61d309f166e8fa1cfda51ee327b21c5a02fa8b2be0c1a834120cb271d657c0b8c2fa88cc84525174fa65a61cc28d9c9292565d661125792863e248bcddf14953d65b2fa8f4aa90186b819374f718ddba148735e8e1c960fd0672a62660ce3a3cbde5257f845cb258322d0625778b603348080dfe9c7239df47b7c3b6802d701f10c8b8a5469850834e27672678b54e3e80ad6534947d66470d53a2907598f5c5de90780e61026a648a32747e5b27e72a64ed4e377a2c9e81a8337e029275d658f598c8e1162d4f3ae992957d66944c41d31b606508522e72298d1e09c2fd3e8851802a9862d23c59f8ef711ee8ec27fd2e3e72a24e9df59479ca70be6dae1e82e53b2256396eb211e257a5b9e93f7f801062d9a2f9f036803de80037e2e2807c7c3c29e116bae248be6b39e1c037a11e0a1b7b846949c47d320b55a250296b17e219ba8a71d31e292899ca3151a23823e467c01695697c5722d3277a889716834b1e5307c2adcf59713e9f1434e41291519d959d916a3832989e7e46e94227fc7632faa535dd88b9e21a027b6ba6a8e8761d65b69a9b959428a9b9ca332fa39161c3e7a38dcad47e3de98d741d45e4362bbae950b7a0d1e91fa4331d2c247d463d468b9ede8df8381e4b082fbae8f173fd6602457c1ea98fa84481c472a6345a62343d6688247bac5fe92718b681457806e1143a33ea02c27a2911e7e7a2fa89514b3ad0e727fbf632167a4b27cfd803be8e1145d3266567fa8680a169db1e55c7a546010ca5059067e828e64828834fe2ec28c80df1257e44952a3789ecc6d72f8d200d19a545fed73d3ae2c269db5e113329d3e7e567a075a92c3bd66570d8f1f2807b792ae00867dd15f8a0804691672771ca8e408a2fa9a9e6f208a6ba9f059e8d595d568f37a1ac694fb6bb590f4f8702df0d3809d11e2d671c94f358b1a11759a04a698929c545a482840da2c8e91cbe108a80359f922963be0e6c8b8c9c7358757095598711698f7840de6672
  | 6, 0 => 0x30876c90680402003f80644500281800ce91800081f050559f1110019ec730e0741a026081c0c9b40800000160864006e00b312800000440000003fc420b000c8020300009d2000000050004281c00000001806010a000240f058003e0201800040202008661f0008c04000101c400604035a28a030061c130400800000a0080e00f50a7a4a32db6dd0ff87d2c4a3b2a5e80caf14dba365c2f60055587b2ab7b252d0d1adace89b160f5eafd9891dcd67bc17f671bd19b745269d5c8eac575d63f744d0d4f2917ee58fac01f8e876e32fb8316631d8ebc36d99c6144f3d88d596d32833dc1f25235845b50aadc291e045927a694be819c477aa07a9b1b1c99caeacb05cab96c25fe20fc02056c8ea4ef60626e80b6929b49d72fa6f3d593ea6a52d4815a517639758c4b2c6f234ad552b587863ecf267ba1f3140ae54b0205ccccbcfb0523c3262acfd74c8da81d7503647e1c08db18233ef382f3c16aa4f6f65e0ceea429eafaa196752366c032a86fb19cc3979d1a7718d607d7ccfedfad4d138157c052f9d529529a7d61be9b6a9f0fd6e67fb3ebb02fe20c5140a9862fd4066d1bf34d54a168c8b2655f44dfbaab5d5ae33af362e225ba3d72d2f37d49397726761284f4ddabab14e770ab95062bd0e1c17dc0c6e6ed091b15fb72cae691b622b15f5b277b946c58132c993477c705ad2034666dcf8ad72dcbafe11aaf2a53a8f63e9a895288db892b3b831652aadaf68836075a0b5e80f57705f01f5e47160b9b91f2833d0c534fdd169352b794037214c305d7bf6ceb3aaa0be313531b4453e92f5744dcbf6ce46dc37b8395853a0c08a6e86c58788073c7da2ebec99b6546a5f4b237b23bb538d995a76d755b065baaf818d81c5a275c082dea4d8bd5f45d64cee653700f5d4dabd4568a4aaad551537cf5b4d5974f6b437aca4e2312817fb34fb806bcd2b24a64702a9aaf541d959ed7535461b89ff462ac36733a9b9012b23b9887d03ec9d73b28c71f59b97341ea8d9a93359bab45caad396e634db95864fdceafa2375575b9b460d16e8c5eba9ac18d601f27eaa87ea80aa42d
  | 5, 0 => 0x121d270470a343030ac2640272434c620c0af840a040040201900066800c0010a00080108167e7452009cabd05529865531d1bac68e208aa85353a20e89e0a7e6c5e032831135b04a6434589f8e8e570986c4775221ecfe4ca0bf3f2c1f8b0fc2e7e1f533a1e94511d46e924c9548ab921934110483a293cd34be90b05171251453ddc80372c1c0fc15352cdaf93f8712414f56aa2f33932289253cfea2e039711db71e52e68923916a185c9066881f4e819c926695c810d5214a5360f6069e1c824ba405d06147636518c9fb012058808a473d9a446a52e80f627579c048e6048f243f581fb24f5b07038517926bf149a25e383f953a3ad48b4a6f6
  | 4, 0 => 0x3535a8f
  | _, _ => 0
def por101Meta : Nat := 0x400000040004c01000260042930f008e01744a49003c80b0a524401d004b0e922005000cc138d000400020000000000000000000000000000000000000000000000000
def por101Pos : Nat → Bits
  | 0 => 0x7e03c1f07e01f07f803f03fcc67b3e319c4cc7
  | 1 => 0x7ffffe007fffff80003fffff087c383e1ff0ff
  | 2 => 0x7fffffff8001fffffffffffc0f87c03fe07fff
  | 3 => 0x8003fffffffe0000003ffc03f007ffc1ff80f8
  | 4 => 0x3ffffffffffffffc00003fff80001ffff00
  | 5 => 0xfffc00000000000000000003fffffffe000000
  | _ => 0
def por101Neg : Nat → Bits
  | 0 => 0x1663c0ba1668b47a848b63e4c63b1e319c4cc3
  | 1 => 0x2ba556002bab5c880915a5ab085c39160df05d
  | 2 => 0x4c488a528000612323a64a500283c02aa015ae
  | 3 => 0x82ed6b4ccc00121238f06150056b41f680f0
  | 4 => 0x103318c71718e5c5c000082fd6800015b6a00
  | 5 => 0x71f000000180086060008303aff6b5bc000000
  | _ => 0
def por101First : List Decor := atlasFirst por101Pos por101Neg 0 3 0 1
def por101Atlas : Atlas := ⟨10,por101First, (repeated64 0xfff8fbc0fcf0c080), atlasCount por101Meta, atlasRecords por101Words por101Meta 10 6 false, (fun _ _ => 0), atlasLocate por101Words por101Meta false⟩
def por102Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0x8001a6c46c12c000664715528deb6f379fe39347efdbd7a7bb43777f9b97bf73b7d3074b1e3fe7df67af4fb37b0f
  | 8, 0 => 0x4f01806d20017b8e340e0331c033e008ac024303015f600028080000118201006160cc3805021902450040180010019ec001e028086a0e012a83a80068180c005e2d000da0b822a60f01910150c19130981a3d385be0004d00023000070220085880101700054000c018003000020081a189d00000000005408000002c0e000b80006035680000000880002000dac0040004800007e020015a670001c000302028000c3982804bb1492a39c99b29222c8efd31a6fbf07664c7409069974a75de6c64c3b94b7144e4bbcb6eaf3f34962c390a73d0a7dae9c298932a7f29c6040875da4d749ae2a5c9961ad3069c9d0919b954e41a6036974b9a4e52547419b71ab0a31d64cf9ea7284b7de8a3d0277805b24564cb8595010a45365519376c126117699ec86bbeb72614ea5cb3b930a6e9c0d3d3a3024f1604b4d80a034da5615052825dbf0731b6494c99f2c9e46426cfda25929b028cd9ccb9b02f951ced21c9a3154a724c0135a598ab34e76a1dde6d8b025d665c9a09f1b466886fd39a3d934a4e9c5d3859b1e7b1204f22c99dab362a84f1fde21968f25a69b6cb99b4936a209cb93972d36326c24d8227152e2e54dafdf6a19460276542cc4193460d746d28ea33ad1527cbd194a521361a1c3af82933f3646941c9922694e72cf65c29c6f96d9329450bc9a1265f26841b8cb3b1d203654fafc569050a668cc419c850906768c842d195250a568c89fc8971b426a848528c49950a289efd0945e9b3e51a62d1884d207f25764b4d29b11464936492cb9d992a124c7c19193053b0a8cfcccd9ba94a48ee4395c6b972a31265d29a88a6de3294dc98aa6b4d7267cd4dcc951ed37e9c8ca81a1172f4d72151a083109325a2548872392d532042c99c7aa89301da3bd4295050a1a55037546fa7463a6cc52889332b34a0cfc89385b24f248ca52944f92d339765c396872ecb26869d29f75b5360e8ca9fd4218b06663061dc48340d63214a11543f892a70eea52816da6f90a0cc36829baa732254c3b20a706dd6244b2f55970f0e7a1471e93692abe56840a59b6393366a1441f81952b4169b692cdf5bbf2d361c295c9830d370a14111c5911a9b2e7c5c1d177aa775a842b7989f0643269c526daa1154a01be2b7d29f14b509b6fbacb4f9b234ce64b74a9b2a4a69e874a94719b06316c11cc44f97260654cd291910a7f58464c184
  | 7, 0 => 0x9e40391b0a02e0c0101000be8a81000b83ea94000103104163f240983a0f058185c0d000102c0231b60121e60000b235470047a1a014bc1003030340414600901e15030682c18070140c0b0083424000c819b41c00000220a00394260c268c05efc0483c02260184810390107c08586db0a20868a4228c1e664c694c4a24b10e7ba630e402f7123de1186b8069491a614220698c3f91e8f8518e14a18a255decb7013de05b81229c4f14dcb9ae1170151ae2d6dce636a46cbc68ea470039def3884adf046a5050a72e1bcf61cf16b1d1cf23a398a9407880d9060d8dbc6822841c5e8d1ca515da669854be212441bb5b6ff6a2fe89476d1de41626d1292ee3a542d072e4237dd3498a58d3ea494d89a4e06dbe2914e904d228546b1ddca447d3c6151c43cba20a978bc51e7b9640a504ba50993e867723daef273bb690a477c1695314fbc698161fcf690f143bb5ae6974c7a1a9f7236a9572a542a05707204266f15885290628c3d6304577bc2945b6c04e89117844626888c2b2147e6d591d72375bb5061e7c2d164e38c31690328a089be2da504db4746db7e2134a20a1c0fa8dd3a512863bb5168fa63c5de61a258a987a85545990aa559d272ea233a154181541aeff4e285803c41a3d3f676d2956e4442591d8e047bb634627587a96f19c5b661616c9bdf09576b8d1666a612de0efa61ed3ea9a60e0bf2e810de505d9a2b25ea477d9ddea0a300608106bbe1fe6aa619660654db8ca6a56dc42301f8248916ed6bb0a9852854ea284d459eda42ea237da0dd6d8b69d1077a4dbe698c53106a5a236a956098b821ef19bc7a8cdfa60d91f2e70021f6829c0a19c8f7cc611e666f0ba18f17fc2a8c7e761f6366290025e4f46d8450666a52a660a4a34e69809a33fda922419ee8cf17c4c1e24b8844e174e9a32a14c643a3d848f964d1d91ea0049aedfa5595e50881441af398830da519983c6145e940c5b402a00d9af10a020a79614fc7a94cd65bb6940ba5576909049a95f2efa3d3a836da53c5bd19a3319b1477738db6f24399a8c11698b694ee8653a392b6d44a941c6d9a6042c6d805d2e0a61bdb422a625214df65879172e8c1068e58948be8ca1a35669a4d
  | 6, 0 => 0x13080f683301001ea26f030f29056e3505020121440100400000000d401788ae2d01001d3913110913040200009700416131001b00af0d070f043801020600000002180a8fd493b681d28bcda2c4f1c503b1b9f8a24ef57cfaa470213f6ec5a4bb745e4962d24a6e1a699a711f38f02622c58475a94cdaffbd53a8c95bddcb4f0ce6bad42adcd2a458492f3525d5ddf58d35b77e33e5b494da4c5a4f6e3e77cd24243f51e3425f79df56943b8c3548108bca5015a411825fd574a72a594943c89a5ff0851a713ad057d4e1eef96d16f689da6159a1d384bb6a5f5cd31722a369fa820c241f6cf5a7e1c299b42b66696e4110c49455ab0ce5b0637287b0ac6697ac767329db9c042f06e4f7213fcdf26a15fb69dfb91b9e1a8d9cb791094b09b4d29e214bb6ada81a6a2365a8bb7c5bedf2dd0a6d47b78db1df2df256921b710f516eee96212528c5945535aa7987326a4970bfccd35c6831be71a05ea336e21629d48603072249297ab8b6cd3eb1e357e6fbe54dbc95015a21fc422f5aed2628f9137a6addc9d83a695b7a3e6c5e4da7daf69ae332fcd2a312bb34b78cb50e1d8255335b40ef0908d2f05c771da5d28a5552f7113b702ac9dea643
  | 5, 0 => 0xa52b44000403104001988b04071c000b042181000234847443240775300323d8251510442284e093b8c4f4aa10127844ea3313db32e4076795151a13b733958702e448c2128397a4960214a51708e803b4b642e732e4b91672e419e3baa48915107329d503b3b5740234a60319d119d3b1f442a390651283b45429e396b
  | 4, 0 => 0x18028dc74479d5b1c9de95c
  | 3, 0 => 0xaa
  | _, _ => 0
def por102Meta : Nat := 0x400000040004c01000240042930f009601734a490031809921244011c02c0c820003c0068330c0006000608c4000080008000000000000000000000000000000000000
def por102Pos : Nat → Bits
  | 0 => 0x3f01f03ffc07e07fff80ff18fc3e630fc47c7
  | 1 => 0x3fffffc0ffffff801fffff011fc783f1ff8ff
  | 2 => 0x3fffffff0007ffffffffffe1e07803fe07fff
  | 3 => 0xfc001fffffff800001fff00fe007ffc1ff80f8
  | 4 => 0x1ffffffffffffe00000ffff80001ffff00
  | 5 => 0xffffe000000000000000000ffffffffe000000
  | _ => 0
def por102Neg : Nat → Bits
  | 0 => 0x88b30f00b2da16436a598f9187c1e6307c43c3
  | 1 => 0x1151252c054aaa4820a896a000d878160dd85d
  | 2 => 0x226e525550204d958d37294e1a07812ba02dae
  | 3 => 0x78041b9a69b30080c9c7c186a006ab41f680f0
  | 4 => 0x40081ce38e3c71e6f002020bfd680001db7600
  | 5 => 0x838f80000000010700040c0d5fb755bc000000
  | _ => 0
def por102First : List Decor := atlasFirst por102Pos por102Neg 0 3 0 2
def por102Atlas : Atlas := ⟨10,por102First, (repeated64 0xffecefc0ece0c080), atlasCount por102Meta, atlasRecords por102Words por102Meta 10 6 false, (fun _ _ => 0), atlasLocate por102Words por102Meta false⟩
def por104Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0x580372061010090bd606e431747b3cfd33f27375f071f23df5b57af2b0fbf2f4b4f53c3
  | 8, 0 => 0x1b350247563480641051050a4004f021f0465f0d1fe820b038a8880833c5400024380c424e37a952c31000b40eaf16808c405001880205a6868029f0100c16000054c0c0406a141606000000205008005a002e8462c020300008588c02d7205052641c58000601c0e0008400b60e12c0043000080c008000400010029c02190680408000409800390c008021700818280e27e4bc2a504a7513c29497ce294e25ba44c7b161526fc6256a6d8bea15462508b547b0815da548be1bed953a0503fe44ac7ab2943169e84267de558974614d9532342834df2c2f58b498d0cbf795020cb13c9ba9a5120ca06b9a6e915d7c8812652c2b922d89355a71699a5c76799bf791c63467b28be6930e956975d8489331a6c9314bf5a546363a54a3ce955634c0eddba38d624ca8d3a8445de64c68b39bee8dccaf98b1c8718d205f97b624d4a55e16f8741a79833e94ca15e70c2eaa4ce953635583365c492b19f198464468560bed2b859f8a50a17317a22c259c49790ab8bec2b0a5452fc48777b5457968a5e9891122d383529468d4a44d8d288d8911e84ea51e1c985305b1a53e84121ba54869b59ef29e59e27b0a850a10c4cc59dc4e8914692c8f4295811e5fc969dd9c5364907959e5c79298e8569301be4931da23a0d856859b646e8b1a554a161a4867ba14a7a32341a1c4bee59ba4c82a845c71ab9fd18f598792f0690a93928526ee25462de6816875e0d26fe53f989385f298c5fd66ebe2c597c4938a1321438d2e4c48bd57d58d4c9b66f4dec39cccbe968be50c8b2e14fa535ed4973292a5fe6345891a4d17b4d9c083208f92761ecc8f18bca22e052ca11e0f3951215421909a3a540af78de1ec467e61532f9cd979590af1851c879a118bf97b3d97915ca54156b64ed850648c13e60ef7b1decb9734aeda2aa44e8b0e84a6be6851830656d5990be47b0447225c672c69916f91731ec047e64d711a25c656b92798300b2139e65ee7ae2148951caeea13e5ce2f9496d8b8d8f917c237568e0ac12ea6713a2b0be3259214ba529d79a4322c825de1406de5a678b499e761e0ad6a13486d8bce5512558bf669549c3a1264cd955d86f
  | 7, 0 => 0xc080f021c04e0f068246600a3836193267be58eee6dc89e82d2797298ca6c16a5e91a43b22c5863a61b151983722e0a6dbb23732a52a2808d990cd3e388c272653a68c8a60b1994c604432faf5d03aa4591d6f999cca812d7c4fd3e2286c4650a9a44a21ce98ccea50768bba2953a7bd6dfe4580cc93922703c6488b91a45a6fd9230e18107fd6e0324a449e20d19c24e88c39c1667159714ca70cca3acd145c89826081f4fc321495808e52638a412650a0794fe141103afe7008a34ca40ca9c1e6643c7801a313e99841e8bd7c14c665ca41d62cbc8f48d8abfa1cd18e588cb067121a3c91e8cf808421430a3daa981e5b59e91248b2e93c33720e9c951a41e5be4d64545b1364988a943b689153e548f4ce90c36fbe5c64d8b061c92da38e50431964fe31587914e475b05afe08d4751a1742ba613556bf13971c8fa88305e8d49c22dd409a40c1e9068b0b5270c8cbc93a5a7fb8a9132a03b5c1456a3c8365c7a22cfee4a5cd21ee941aae2c26499522c5e7a265d5246c51a986b2f971a268a4040a65c6e916908b850d5c6e69c51297327e1d290397a2bdf09284352716481b8a9a1ea5438265c7a17e6439753c9c8ef3b2fe9932a53a68e00a38fdc0336254680e99422de87749b0db0fb8ccc9ff0e8b419c9368c1fdc88d69c3e30af8b255a8ae9c2ba70a085b8a0ee27a06266397e1c248a096321d0fb411716ebf874c806bf810893cfa8b2be64d18428299619459168bda54c9a55b8b552575b79249d4ec7a19a102887cc9c9467a3b99146a04029af561872805d8416a03619c271c8e98c841c93264301a6b199a462c4607afdbb347124680747c0c670c38b32d38f4533a5725c9d3a670d417aae8e248bcc9c85a7bb8a67247a30d3c0e4f3222d6270ba6313269be62c27921d5ececa43f1c8fba20c270279949280b79c1d62cf882469ef34a216a000c981c1f03c720ee1506790f1c961965a5a3345dafe28afa62956c2b93a45e895a20a13e4d5987280a3a42aa6043852f22c9c9d1753ae97544698dc69935a15d7fcd1c90e39b91cb324f2d22c579844dee4556c0a610fa3c8a8eec5314660fd69c79a0d65a97296e97e44205108ccc6804da24da0c3162519e33299305e8db82281befd744da8a6c8b0c1e90ca654a8e0a57be5d1468a271c6f953be5e964499360851994ca33617a1e53a5d6dbe5d06c69b999e581797270af703222cee8b8e602b87001e1456a4521e8a072d862c2a843025075a4d163e689da46109ca5019b3619d16a5691715169159921d9fe65a0451a2f4795a61ee282271e42153afda2f274545e52d9430e3039a3b46714e41145aef949b9a3ca69904192bf8728e70998b2f5c00c9054a2c697a2f99eee702d22c32678712715981d1bf1e6fa5ded5e6ccc9a6977a4dd7e1c7a2518e2d578713cf14e341b2ab
  | 7, 1 => 0x137ce86d222401464f7250a3a621a30780002031616094030e0000c3d004dc3805360c50c1e000040c00002a80a03a10002a0d060243461000137e0185360009a0483c08ce418a4036c0e01002544691018cb1b800006830806dc2509655f0090c1de701d0a1e80a01079c40403031f800027000050110b012e60102800122f078000e03026061004278008e4001008000b0016
  | 6, 0 => 0x2e17a2432ac02094ea77000861825003840acd0880000930010c0074358008c012600434bb06848fc25040007b2106800b816099d400051403c1e098a0000001500c5fe0408004e816129a4260111800048a0282c00a104004280005d5c00000301464008885c31556b0280a02000001a01010dc000706810021506800061a010047000010300203a58240200003081824067207bb29669b04cc9e52c7c49f7bb5f9baa613afad8cd0d4c7cf8d152b81b9484c613507554916e556640f8b9ea563791a6f021c02598efe6e2383c36e969caf3ab15da1ed9ba8db0d999e0d1679b346f9c66efa7a7c13efb2edb8851574300d91d9f4c65995d7af6f9cf3ae36d91fcb13e92b66ef4168e73c37de9a66e4ebffd516a961d857fa0dfab13e9bde8c4dbd4583d0d101399a6ea89a6a7c52354c6af2a6fd22225486edf36236bed9927e2c4beace0ac5b52683c0a12bf029ee7458e6c55bed8517163538c96ea5256c3450ea43d6eb9b5382e26668a8c30aecb10d1a2de78bedaf629e08a6cc2b53445cd2ee089f0e3b029a7629b8dbf5a75ac76fc97e64160c6bb2ae829db5aaa5a14c55d9956bd21360366bba6179319140a75aaa375526963f49f4e98e7bbf0e14d4fb5d36a3c7176a3cf2ce70fe8e5998519ea7341a7d3134506aa1251d0f314f9589d6724ac67d39d7695c0546e289a4c2f43c9d9df748fa24a78af96156ec75312f6522ae8b6fb2333553ab1a35ebf0f69ea14ca38acb6fdf619b1baefae6e8f01aecc97585b345df372e9f6e54f2403e60f7a517ac0de2b0904c2534568fbeec44a5461bbec2e06983aa48d514ee0b0ba93a42bb56e19ab0830d4c79df5178ce4d4516a407a39d56e6ccb56d0428db5baf4ccabf1309a2df454eab0d4a1171516fddff5084e804f14f2cd88b2bfa4922d9368a748535dc7d394d76ef24875d28ec1bd68a2cd7338702d5eac290db58c501e880d925caa889c7c354c9756ab626fa27b350cd381a34b66015c92fddcfae1ee49172b67141eda0ed949555178f50dcc24c22f5ea0d24cc88b4e1c5815e71c6bad54cc7228116810b54a6498fbb199984cc6d517575d8645626809523c330227162cd8e64cefbd1684a7a206517dfd10f7a8d71b2e05edf9568d4ea078e2622bbb395cec46ff1d5213459b5df7208885759bbdd61cb22ad77ef07d56a9a294451336ccb80aff47a6679dc951b9575457de92f5518d05955705d91cd81bed88d5302fb67612db8fada78
  | 5, 0 => 0x9b13a04800962c4c8008c00c007c9840049b81000030154008d148017440616abf7a3e40034509d4b0ecb8f30f48979cd0d3aa490823f8e294312a94a6df20851ccb54db0a688518a26a412854682053569049c806a914c24a02749132688524413429b11054cfa173d122632a8ccca34f4844274f0fdb072f63960a98ad152899073f8228aa51628982d53a79ec3120e08a08304328928d1ce849f455a9056914e4a63f514a229b51648a2d0a987a45414810a61b4c52291288210401e4525268d1447e91044a6f10355284076672d991d9960a1e989a486c2404ce4473a29241ad305949087f50
  | 4, 0 => 0x44e13b9915b4
  | _, _ => 0
def por104Meta : Nat := 0x400000040004a01000220034928e0082016e4a49004700e1252440208057ce922005400b8238d000400030000000000000000000000000000000000000000000000000
def por104Pos : Nat → Bits
  | 0 => 0x7c07c1ffe00f80fffe07f8001cff998c7e27cc
  | 1 => 0x7ffffe07ffffff003ffffffc631e1e0f8ff8ff
  | 2 => 0x7ffffff8000fffffffffffff83e1e00ff03fff
  | 3 => 0x8007fffffff000003ff80003fc01fff0ffc0f0
  | 4 => 0x7ffffffffffffc0000003fffe0000ffff00
  | 5 => 0xfff800000000000000000003ffffffff000000
  | _ => 0
def por104Neg : Nat → Bits
  | 0 => 0x1cc3c0596343886d4ec7c8180c6f998c3e23cc
  | 1 => 0x25494a02a954a904124b52a821161e0506e855
  | 2 => 0x4a9494a8040952b1a594a55182a1e00ad015aa
  | 3 => 0x6e734d660101939e0c062d400aad0fb40f0
  | 4 => 0x30739c71f8e7cde01010183ffda0040edbe00
  | 5 => 0x73e00000180060e0000606037bfd556f000000
  | _ => 0
def por104First : List Decor := atlasFirst por104Pos por104Neg 0 3 0 4
def por104Atlas : Atlas := ⟨10,por104First, (repeated64 0xfee8ffc0ece0c0c0), atlasCount por104Meta, atlasRecords por104Words por104Meta 10 6 false, (fun _ _ => 0), atlasLocate por104Words por104Meta false⟩
def por105Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0x103191003c0087000001640ad0f4f5b1f8393ae2b374b2f9fcf27b37f436f5f8f7307473f17c3df5357bf23afd3
  | 8, 0 => 0x4007e00a051c0802820f40835a845426078382f930180810001b0dc5c2e0a00804000198c08636d84b1e1d0906000007a00406020181c14bf1d008047e0800c0480110000c5e0100c00062d168020202800041b818040e2b0081486d248f851ccf84be8b0e147b47f6926cc28995265f2a0ce459f5bc322217b00a9358c116322c0c9dc17c30a644a1528b67072a0cbcf4ca0a6952a089c8521e69033d4e64bab585902567e64b1c5687110a4126b88e1853d1a7d2654e9f8b06f6419c0c8a041b0e36a1404e8449b4d76a14d9fc96e9d240a5cb32e1a13c4e5da2216d05bb54a2284452826929304e4cb4a9c63b4df088ed2758a13f425a94b93cf17b4cd7644b45915db4432d22c46864e93263c1f0c6db39953a82845239c15c34a8102cc99e1593066e64cc5894f853a2e14114d77b228f2a8af07e168a14a4294240849d12dd250682fe1990b0a705a9af9205c31e81ecfc99c8931427604c46818d362f2486eb6da2c8a23053eccb8b01c3320a0c7175e69a7264a6424b992320433e348349293073a7694b158a6fb24b6a56e4aa056902360270ce8883029378a6609e10bc32e20bed3d9e4188835e4cba7d68d04df5a54b4c53830e536a140a4d38d1732762c351427b0b425c5679fd85896fe4c560c5db9333390a0c7aee139b50a5292f4c9e931b3a288a8498195247e30bcf97de59c2a786847478aa52732224a14a8f5fb4c20654cd28599170a1e4ca4088a094b36a4459f4247222b62540c48a9915224dbac1cc97b2f234e2c00bc1a126152e4c9ca8b95111e2cb6d3d8d1704f731570c19449bb2b0a348c19d3942fe11bc09585993f2a145214c8e7b1d1a00aefce9683133a145ec469560bb3a099a4499d99888f262c7ce997c845b304ed134a913293825ceca91a5150e118f0ca94853ad1391d0928a93045e2a44ec3989d305f760c0418d6fb4ac760c342864fb54264be595d194041b85585834b41b42e660cf508269851a4a146c98839bb4281ecace902d085f3da249f5669b4ac3e5663d8c13931a0caed24cba1171a14e6c37d31192fe291a149a0411906162ccc7985f034a7d0673d99951aac61ece28e19920dd409abc58b68af0a5dba24cca91054a6196d459097042d66543d25c2e891a795a5954589172e4e94cbd9b93224741ec12be136928f6225034d95692eb69e8145a0a53b42124e64c894085166e70124d6139f2a322ca92506eaf262d064ce8e67b5422446d27d33996ad809ebc28f69ad402a94f42db8d132e8214ac5979d267108dd08f5815b5490a4c6468c61b52f4d2614c93a4385e151e5a4c827b41d204e0c5927a8491240f0cd427b2d326126246a01305261d1acd098a1212a42347b7805e973a793cdb38739bf2a76521528e850b421634bccd313b0c1229014195a513076cae2b45856bb270a74ba3df
  | 8, 1 => 0x1bd73000abf01b8949ab74036c2453008d1da0c070469a0403b800037818080049000853cad261a4000004154d1391a810040a004c1600127d4c0c201685018d700084068e5b0581425740040219019e06e000505466041a80086010784046051488
  | 7, 0 => 0x1cc325361d0c9a7640a089b53e980fcc7a1cdd9878b2ce304a55ada8e1307a09a89b996853b028dcd2154194032097b492b54e60996114ce7721218ce752201b1114ea3e986c824c97924328e6509655a68e0039d1aa32fc98645fe304ea5dd6376fe98e48295bba4849a257e64cd332d8db876f8dded469c76c5eb609ab657234757de936992fe8f3e6dfa9b7eb6be985e9a6daae906ba41859f5f7a0ddd8974651158ed392b65897a3dd5c14b8a17d979169eca715f990f2754e8c26e65aba41fe91203cb9e71499a2c5348267895aeab8213de17e61e45185f4f3e28fac7c529f8957568a704a5323e90a871e99b63170541afeb6a445c0f87e5f5f00b4ed2a0954470967d75a6475d80b7959a99d95352a5d027449a58537b8c14c978ca45d11119ad94f2927ab631349d22268fa3b4094ea729ada14b3a21253a0ba6684d5876de6cdb029d7c5be55685c5d431a3bae7259a424a8f65661d67066993a134b653d6dbaf83b61e81a16209e149b42b054ef864a09e9417a11a5e30947b1d003666c211326be6dc6476f92694b1533061f597c61df08f46525a79b9602dc002467316ead8b72e9691922586682a64d22c9b498f1becd7030290ab9851280f69917118ae65d7de4d9a3d15d046a00d63eff992a5c8cf8bbfe91b105a6a75419c44e3db63326a03616433d8a82980954c0b99350d5029d0ae9054a4479ed183b9524738a607e8f468222e8e317a125e97328a0a0803938c14aad05a0972b6825cdd0247a0acda0b99696315f09ad91cb67560e61578b65d876f6c09da2066c044a063a52501e5f65dbdb29a8c900803a7a48cf4ad941ddec31753a956ada5799a5229725e2d4e49970ec974f4a4eae7361b4ba828a1fdd05f9923dc45d8b41a4861704a69848a036da8cf078e211d7a3a8e9a058a18dae378cd5a607c7961d19dba3a15b637a3b39a8276e591d1d55aada6562492d9f8cd783da05b6472b688f17361c5ead29976804e6dc8db7a67c25da649996d9f1ec8125650499f339c8fa9952a709b61d7dcb3472445a6379c18671436eca40e9a841294e9aa457a02488512c0682a047dc926983341fcc958c29077996223e067b5368d345e65e27286a10270a89c79e90c79702cd2396bc8e98e449b180e82867a65132a40fd26f23b02e7c85925793d6236a5d8f91a3121e50274975a9a77659526e8a40c5d027781e1962529ab5708770589ecea8054205a3729213b66a457de48f61895a81197ce2618ba22ad3c299a0ca65279a5952637700a664958a26e60f563d7e7059a3f1466ada432640257a5794f6293ce1e54aa4709a1e053599e497630e5cc9790764efe901f31e922538a68f23787998e25a049c165f67e451d91845cdbb624eb641663374b6703b703ba109ba41cd26896c33c269a8b48db6497ac8dccb18c7301638
  | 7, 1 => 0x100538c120040b02ca025591000000063c0003100cad66e2e384071fc006287130803014bd04c5313833000790b01b00c9c0000009c09000210f83406c4742c0b8c4e304c34000fa019835100147d080684f028a1002028d02c4f403428000080a0203001481344000ac040380100c0a01c7c9b03f04c007000605c05090640700100801000000ac2c248160240000820000110083b0582c00dae0040a0880911004008000042a5a002134010080a00402044030900f18400100000001001800004080fc140003e000027c401048190542e01807015e902c0007c00028070140601dc066c2b0000704d17004010040000cc702c5400800000010142923008000011d456008114c003150050380a00265a3990de30545390de94e6e8a5cd024d2b611ec7c3667dac80fa5c1cca699a1934991d290fc80cd160f6a54d2114b49c5270ae5d0e54cd949aa5c95b6a73d94276db369b117a6ddbaa30fa69a6cd718dd12c1a47a5f06d4f8dda6550397e173e71be9ccfa67b39a7a6690a1e40b9c71280f5432b69049701b5c0be720ca49328c1e5e9ec6b925e8969c5bdda329007e50610197de1c105f30ee319c27d5fa6a450991bda45cd26cd8212a91c995ce1aecd992325829a44c93b879c124f49a74045e9f19c1dd3e89928329957993d524827e3d5902772241ca5d3bcd189ec718b588cf468dd69177863c06386bfa9f1668b6dd8f6f0398c7e82a44d1d0cf54ab5f1025bada15ba856de2dba27a0a717c750096e9a8c1fc0e386c3964f238a57e1b90827b2808c9457a31a77302e74bca4449d6cd21a09e9d356826515f9761cdc53a44226489856f5c6cd994f4a49a475be756073809c9345340a48a867dbe88118a129e87f432da70736fe6e64dba43c6715e7529d74c18c30991d79d65de9eb7a1de1f34942a0dc82a064899044fb3646308b7c5c81199229d7a6a5cd20f596a55
  | 6, 0 => 0x4897096800001378540c11018a80800030281c1705148001115819ee30101f10004010140a0a01280092604858481d00028001c0184000e30080014151243c22018a80000092210c0400108000c03d31b5bd6ac794a923a6c9ece1c0e894a91c1d10a18a3f4c079163fb85fd81c0661eb7de86427f992e6e145181bbe61f5c6dfa7a38a664834bc6664c0212046fa8c0d47a4c0c59545e243f9587c707592174c8a2fa30a4292505ab88c13a45550cb7249c49a7ea66eb88586543726bb987468f7808c6d0f1bc023330d287de70a0e814c424ea9c1ec6e28c76311f5b2324e9519a1da43f8e129f743f763a4c2d65070233108e5764095326f660f3bc28a26348c1bd26553236bb94925ce647ad213a4805b815df78c1d0d7a194b69d2eb37ae59b5789d29a91403b3c1d4c7bac17c9735f0d333651118d753655b4866f0438252ec3c368d7ea94bdd7cb852bb1abf499bc57cbd61ea8ad4c542d5874e12f688fc308bbc6dd8244e23d4e219883be58c399cdaa43d3019c708bac6dec8eae10fd95f39ccf4c128d142e30a1205537011a270db1b4c4caec94b7e496259d1463645a98a18e59b70c1d4c98fde666f916c07f35597685af48c37080f143d99186e7c95466350d93036a794bae523311b7dad64634ea3fcb077787090104d826af57650d7a33cd219d971c1a0d9e74f531cf9800ccd78b7949b8b582704d486ec66d0672521f1989ddf1b71406ea11516573e1db755d6e34b15a3230539c6d6206d294da09493267c79073c224e45d38264c7e114c4c5421327b3806f1d33480ee7a3a6f9827153be65bde21c390529826095d28fd48521b866f79c598e2a461d20516e8d93232352cdb83b349c8d65e57096e2524c41342523159ce8d7f18c3897c4b02eb46da424f9187c30a13072310efad08d988509d4b92208c6ccb089994f6e08279c1b08eb5c03ea2334e52b0705216b5287d98206889cde637433da866dd72b71e8cf0a08e3f6e35d2955ec2231c28aa8e88dc0b02b4f45ae31b780cff188699876084d88ca4c417d2216754d463c6704b9d454c7ef3d33cb4cd325e5538b3e41da706fd874a0b7b21adf200e06c6e1292c6ba62219deb6644251b945053b21e346d519c0d81dbd10f4e10e9c886c05b98cbe76ed9a5ee6705a9ce374df98b6676353180e3707b1164e1495636d2785186caa1fd5cd93a95d20b4520fe8e52e072b96666e078e8c4649816463d943f8a216b0a9b47dd999b2e413e3cd38026454dbc5dfa5f3c5e86f12dae02e08ea9e58627198204621f5b85a6404ae6524e71aa97c3514ac10f6f0b7605ae443198864e011b950f45f1b9eef5221ba5e1484dd05a976e4d922483aaf97c333f65c5a34753ea21eb0a371ad4e043e90f238f5b88c36065185ae661cf4d7c494955ceeb8c1ad433a4fb2c284a57cd510
  | 6, 1 => 0x15645009314ec02070020a0103b3cc401198080002400219e980000194cc0aab0a96c1900018f80580008000f0ec0806379284b3e340f83c0138174191a0a5f8262e01814009303868320028025741b0102800bb0c016da110100
  | 5, 0 => 0x4a0e4e5d1dc14e06007e004460264600120012006ca833c412ec6aa444aa1228006208ba06682843a22e600e04001000003c4c0003580e005211841f865050170a460c000096081a501e25102810023998b21812a2648a52142621891fa985e205198568e42c9da3526d9a0b0e48946e72679101e4daa27317304127d9488a6d52f4a559fde12e06693b3dc51b684c23905354c51a4408d92c92442050534bd230890d147b59e8491a2f40e73f98a4321393495754b6b1f978cb2072e4484626470fc2090d3625426c294dc87f8e4881a60dd12d6600a458ba50094e925ab035a8a9209dd504d154a1f9d8152a14697e34961ea8544e46c8f4955b8aa0eef734244f7bce8914d46489048c09cd954e4a617c9554266389b3504a629581a069294a95295339254f9316464ed53a81c471287a4cbf227ba9ab6765e9ba391621038ac9887f74365829ac9223f2b9b520d1a1394f0840374f431b0313a606084a61226540b40ed12f4f725225e698891783f642607cc0287ed14caf13391df373d1a3bbaa52054ecb52c424591eb04f6267eda2a581fb4d4d1e698f2e581ec78f6147b3e343f2906cf74690103f81195514c1890d63fc09fd2541b89c6f391dc88912a3690de4e1a1fa314eb8e39b2da8a4a04f58465984e5298370e6fca7864f13a4218d95c9a444a021bcb142f8a53b4d52910548aca761153cc1ea04984e9cc63f8f9eca54da66016530019570f48a90d86854103e4932c6c073d1da6b05298248d5391f1fd414a5ca2c74c7ea9c49142c55513b8f27e393a02a76c36bf181814450891c2405a9b1ccdd29974
  | 4, 0 => 0x3801404151011423a6aea5b09e9f9ebe1d50b55bd396b4396bfbdcc8132209ca69c0cb4675bd6de762eaf317fd79f035
  | _, _ => 0
def por105Meta : Nat := 0x400000040004c010001e0044930f00a701f25249006c8140a544802600691092200aa01da540e000f00160000000000000000000000000000000000000000000000000
def por105Pos : Nat → Bits
  | 0 => 0x1e1f00fc01e07fc03e03fc000e7f3ff99c58cc
  | 1 => 0xffe000ffffff80003ffffffc718fc71e1fe0ff
  | 2 => 0xffffff0001ffffffffffffff81f0f81fe07fff
  | 3 => 0x1ffffffffe0000003ffc0003fe00ffe1ff80f0
  | 4 => 0x1fffffffffffffffc0000003ffff0001ffff00
  | 5 => 0xe00000000000000000000003fffffffe000000
  | _ => 0
def por105Neg : Nat → Bits
  | 0 => 0x1e0b142c68e43d428e63e41806371b799c58cc
  | 1 => 0x2aa00055ab2c840412a5a9a8308b470a0de055
  | 2 => 0x4445650000515191a54a52518150b814a00daa
  | 3 => 0x1776b69acc00090939f06062da00eda1f680f0
  | 4 => 0x1998d8e3719e6e2e000080836fed00015b7600
  | 5 => 0x8000e0038018703001830303fdfef6de000400
  | _ => 0
def por105First : List Decor := atlasFirst por105Pos por105Neg 0 3 0 5
def por105Atlas : Atlas := ⟨10,por105First, (repeated64 0xfee8eac0fcf0c0c0), atlasCount por105Meta, atlasRecords por105Words por105Meta 10 6 false, (fun _ _ => 0), atlasLocate por105Words por105Meta false⟩
def por112Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0x4140000867000c1b0603bdb97d793e3a73fef67af6beb6337ab9f9b6fd333a3e7df
  | 8, 0 => 0x1040e117430b8e05401880806340d8841280400246004094840a800196c8000740c0030051848280000000c0c005c0800002040000000283045c408101464701010000005cf77f553f17b3e8559bb6950a1d5bee6f95ceca31e4ca4bb95b1a339d7091b9d629b35271a7a5ced72ca8d075912e8758e5ee7b4de7575ddd696ed1a6e9739ce07b1d3e2a7267d46a91ce671a5d609b01ec073a5de1a7568d5a1a631379852ec76ae9459321da19331ce39fa5aeea53136e93352ed9b229469db67d177a5bb656a27c97b2e6c3a32936891868c8a30e5c14fa208a6db9ed275b5268a319b96934a8d39785ed67f0536c6da9ec47fd5fd47f8694a932e9526d95cf06ba9ae577b95889b0a9579d829554bc5ce4a13a8d677d69ce4fb54a26db1ce2974686ea5264c2935daeca32e6e0a1266d073ba94ea51e8cc99a694393169eea50a9449b326c9a7d53719b129537b1a8d769966c69b592e273d68c59b5dd8b933e8c9
  | 7, 0 => 0x16a8c030e89a047f92c02400d125fa7e658fc08001a8301a28000244a262c80002546c80c0a07000443414000205e00388058c0004800923100078701d010001c0f04805c81001048083e000181235093c42a020c80070000593000040080c34265b000000019028320003aca7a7ee706a2b9bed8a0d310688a639b69b6624eda3d953c4bcce420b2535a3c3bac85feeb318d9399d1e25ee0ee77fa394d319254e6e77ca7034168a621d43587d4d3e9ce9a4cff07a3aa415b268474a9a9dbe51d61e6133d6574b338535b668ff4171b6d2a029c5ee9387a1850db256bee954564ad3a61d24f010f790bc1c16989afd73958db89368ef8fa3598cd3fd09ca694a4da1304d8ca7c012f8fa3324be024f1efa1b529cb8cf5fb2b474aa39cbd655f335067372a43e8adb69536239e9cbe4d5f4c8e2956da43cc1e7b22e5029502d38e1f72b361da6973c591d2c14da26b9a529ddd2b70588a297d36227b0cf6669b0b3898a48352b987aa15285e96b0e162a6b3405168f253d8277d0cd8c1e4caf073a68338991e47ef105a282bf4be7cd34473a28dc18bdeeeb367b82cc4f911de1d29787cadc94f5d345470398aa3c5ce8e4eac42a5413a5cdf708f92b9b12bec5e9917479983bc41a89ed074c79a3ab53c0e62dee906788dd3209cae73d627d83d39ce7a84ed73a63bcda728ce6f5629c97cf45e8e38e7666da0d1e41f722db42830dd1d3dcf42fb3f7d02b65925e134c9a9ec253d5a82c1251492b6bca19de5eff4aa3a0cc601ce17361a7ab63d9e1f4b65f347802c19b1defefd1b6ba451c25f6cb4a5b97afd39827b2b363e780dd1e0ded31275f80cda95369850f54fa78e53a8a629b235f7f86c85ce02a74c5b949c4f535ceceb1827b86ca8e26ec8ee827dc3508be4a48e7877739d3999db050695a64053a229a713d6c77add0e55ed254e782b9a3bdcdd310d9959b9053d629ac1012b
  | 6, 0 => 0xc2e2cb540634001000e184270e0040a0608080003802e96045808e22186009000c6531b833be05e96dd6d1c9baf195ae6e224f4523af15615f09065011eac9448df03b49842980145aeaa75446a33bf55c3ac2553809d6bb9b9ac9e866d8738151ba04a6a9538235195b9a6ce2c3b329d84d2448a2f4657a1c195bcf6a28d653971441b5bd42e6f81f28a47e05b56b3eb30369bced1ccadd4f81771614d9fe81138471bbe7e1406ed46f6cd087d310d42a46d49d6a6155c6930a3f31d0bd98c82dd0be83029a65117956e5476a5f318ec9cda9c
  | 5, 0 => 0xa6b11caa71a9ad
  | _, _ => 0
def por112Meta : Nat := 0x400000040004a010001e0030828e004400a34a08803000891d24400980150471c000400080000000000000000000000000000000000000000000000000000000000000
def por112Pos : Nat → Bits
  | 0 => 0x3c1ff807f007e03fff00ff007f9ffc3cc47c7
  | 1 => 0xfffe0fff80007ffc03fffff199c638fcf078ff
  | 2 => 0xfffff00000007ffffffffffe1e07c0ff007fff
  | 3 => 0x3ffffffffff800003fff00fe007ff07ff80f8
  | 4 => 0x3fffffffffffffffc00000ffff80007ffff00
  | 5 => 0xfc000000000000000000000ffffffff8000000
  | _ => 0
def por112Neg : Nat → Bits
  | 0 => 0x61c0b58a2d09162154b18f9002d8dbc1cc43c3
  | 1 => 0xa5560aeaa4122aa4415496a189c23858f0585d
  | 2 => 0x4aab501048244d4b9a6b294e1605c0af022dae
  | 3 => 0x82cc63334e470040938fc186a0076d075680f0
  | 4 => 0x3318c5c70b871f2e002020b5d680006ab7600
  | 5 => 0xf000006000c00183000c0c0dffb7b6f0000000
  | _ => 0
def por112First : List Decor := atlasFirst por112Pos por112Neg 1 3 1 2
def por112Atlas : Atlas := ⟨10,por112First, (repeated64 0xffeaeac0efe0c080), atlasCount por112Meta, atlasRecords por112Words por112Meta 10 6 false, (fun _ _ => 0), atlasLocate por112Words por112Meta false⟩
def por114Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0xc095a9681061fcfd35faf57a353df3f13c33b5b1b331737
  | 8, 0 => 0x1914932e951d2b002207a001843d3d4e7f095068980000002b00080b0f0d00050a01029a34940400000c50240300001f290500000000831201060003a201569e5667d103a389014607d1a8458b369417b186c21f15e6ca49e2c2934657167b27077931f4f91864c3a131a61a1119ee7b283418b2d4311dc54277f324cda51c3a19c182a7a5223422b0234f2bc64c567a24d01985f4e9745ec9a50dfec7d25f42a1b15cb8d282c76fc670a678586ca0068a72b28bf1a50a860a511f50a14586e2f10aed19c43c78bae2c92d3272751c68432fb64e797059c6a1029400c9cac8a5165e19305f478b3cbc0a104be3970e0877d29f43971e4c4941e94a7b407612b9ca6b8b223498d2e4878d95a71a0862c3932d84b829d468a544ae3931e3485185ece8b964c6a41cbeb939a56793c4be7929cbe10f0caeb95ad9cda11d5b18d1cae18dae4eba6847408b1634d7b1294ea5319e09c99be18f023457b3e8612dae527
  | 7, 0 => 0x140081002280002335a794c09700108b1d8e020fa58007080081818185894213080c9b879389803211000b0037042480a30f840d960205d31fa9a3747016f8c51cd9c100fc12742a33c61d056f24863b2d1c829918fd129933529d5c022f19392a9ba8ddec390c47992e534623e20f8168236b6d95c23504148bc349409aecb4c9a7b0f53862322ee325a39846419eca1178c7ca43a87dc800d318a51c52055e0251b869280bd8de4f0f028c792149445c6cecf017fa2c5935c837198c8b4f0bd0280e12b2f690c390ae3c5ae4549397ce461baa6f28fa3ae53969e4e14c6aa3a9bc23e4a4ac82b920abf461e03545867e945318e2e60d94068903c8a2980d1e82810d524d9a2314d63a04c3606de434ea506e103cd42570edd57a023d286a9203489ca49045a41e4254e376215d1caa8e39334a8b29414628a314d4aa73cb6c729a6ed800830c3aa91fe4123877ba2b60ae56af4a8ca41eb40069e312f87991b370628800ea1c820ac59be9231307e74003f569e090e81b750f340619457043e702bb7446087adb20
  | 6, 0 => 0x1c66e5840043006401c00802c03005035d77de393f8683270f46dc799be743206f76dcb995b693170498ddf092d4a2d1f565131065d35501c4c1f661cfa646d396e255d8df85b64695d42a996dc4ed6965f69d182517f491cd06d3890dc095f024b35cd966154f526f4494b03
  | 5, 0 => 0x221c310e9865532a414e12
  | _, _ => 0
def por114Meta : Nat := 0x400000040004a01000120024828e003e00a64208801c804f99040005000bc661a0006000c0000000000000000000000000000000000000000000000000000000000000
def por114Pos : Nat → Bits
  | 0 => 0xc0783ff003e03ffc0fc07ffc0e7e7f21f11c8f
  | 1 => 0x7fc3ffffffc03ff0007e00719f71c27fe70c
  | 2 => 0xfffffc0003ffffffffffffff81e181ff81ffff
  | 3 => 0x7ffffffc00003fffff8003fe01fe03fe07f0
  | 4 => 0x7fffffffffffc000000003fffe0003fff800
  | 5 => 0xff8000000000000000000003fffffffc000000
  | _ => 0
def por114Neg : Nat → Bits
  | 0 => 0x44380cb0d0a2165486427368062e3720f10c85
  | 1 => 0x919c156556a422e92057418309771c037670c
  | 2 => 0x834250010254a889288908918140005700b15a
  | 3 => 0x106ca66b98040c33cf361022da01da03da06e0
  | 4 => 0x22773b8de39f3f010c1820c3effa0013edd840
  | 5 => 0x3c00000e00183002002041037dfdedb8000000
  | _ => 0
def por114First : List Decor := atlasFirst por114Pos por114Neg 1 3 1 4
def por114Atlas : Atlas := ⟨10,por114First, (repeated64 0xfee8faf0ece0f0a0), atlasCount por114Meta, atlasRecords por114Words por114Meta 10 6 false, (fun _ _ => 0), atlasLocate por114Words por114Meta false⟩
def por115Words : Nat → Nat → Nat
  | 10, 0 => 0x0
  | 9, 0 => 0x13400096148300400bd5b53af1f5f573f13df9f931b83373bd3c3638fcfa333176f
  | 8, 0 => 0xa3401903205597803906c2b2924ad94068924176b1400290036801704200304002908001d120100020d2d4d860d0300150700059900680002160a0084056c01020c010011e2911a5297787d4e346a5414f8794a0821f255b08b350728d465cc1d29ec7a5499f8892a4d45e8694c930df485ec65d499a9f472bd23437b3907350d285450aa342a4c29a18b0d26c671d4295eb15a9a50a2c07d12850299a841a5457b056aa5c18d422c28d3d062931c6c299c97b40eb17a98b217aa9319f50a1252707b368b02d48c617d38bd72fc02d059e29004f865d00e862d16755f4567c42b093244f87b12956a55d1f10f315f88b3df4c47aa3407b2df577b203308d38c749341878a15c5f8a086852935df429985bc48d58ad68b39f4b4fd290d47a5fd20f424c40d045784788ae0a1318f87d594785e8a4cc7b162c98b198437b5a949a5064c05fe16f8a552916a54e34d9315069a1295788b563ca56d28012f99ed38d2690b7d3e4d57b5e4c1a44235565e24cb570d9ea7d354308b323486f0decf
  | 7, 0 => 0x171c90105e3dca0000841c18a1827844000274781a3bc3d0068856b4639431bc18690c14c767c31bd9528e27400d642eaf2c1e84d48829f535316a98c93058820ac1dc228c747926b2ed0032904718636d89ce14a8ed8cc09a44f90ea9e07f3e92a61e290b260b54765702fbe176705904049c233d995ec61040f7b36530ae307d38219c31ab0621818f463a3a441e667ceac446
  | 6, 0 => 0x4401a26f777b16ece3b00
  | _, _ => 0
def por115Meta : Nat := 0x400000040004a010001a0032828e004400b43208800d001e8cc38001400140000000000000000000000000000000000000000000000000000000000000000000000000
def por115Pos : Nat → Bits
  | 0 => 0x3e01fc0781fc0f03f03fff033f9ff8cc4891f
  | 1 => 0x3ffe0007fe000ffc003f801cc7e71ff070e18
  | 2 => 0xfc0000007ffffffffffffffe0f8781f007ffff
  | 3 => 0xffffffff800000fffffc000ff007fe0ff80fe0
  | 4 => 0xffffffffffffff000000000ffff8000ffff000
  | 5 => 0xffffffff0000000
  | _ => 0
def por115Neg : Nat → Bits
  | 0 => 0x1628d45290e44521913cba011b8b78cc4890d
  | 1 => 0x2aea50a5b220ab64829d060c45a70bf070e18
  | 2 => 0x6400000014549228b24a24460a8581500152b6
  | 3 => 0xa8d4d193000000cf2cb0408b60075a05680dc0
  | 4 => 0xd31b1e2c679b2c000000810dbf68000ab6e000
  | 5 => 0xe01c1830061c300c30c3060ffff7ede0204084
  | _ => 0
def por115First : List Decor := atlasFirst por115Pos por115Neg 1 3 1 5
def por115Atlas : Atlas := ⟨10,por115First, (repeated64 0xfee8eac0fff0f0a0), atlasCount por115Meta, atlasRecords por115Words por115Meta 10 6 false, (fun _ _ => 0), atlasLocate por115Words por115Meta false⟩
noncomputable def partialFixedCheck (raw : List Sig) (T : Sig) (j : Nat) : Bool :=
  decide (j < 422) && properB (cfWord j) &&
  eqF (movedWord (cfFix j) (cfDomain j)) one &&
  generalMapCheck (cfFix j) raw T (cfRoots j) (cfWord j)

theorem partialFixedSlice {raw T j}
    (ok : partialFixedCheck raw T j = true) :
    Slice true raw T (cfDomain j) (cfBound j) := by
  simp only [partialFixedCheck,Bool.and_eq_true,decide_eq_true_eq,eqF_eq,beq_iff_eq] at ok
  exact generalSlice ok.2 ok.1.2 (proper_of _ ok.1.1.2) (cfLower j ok.1.1.1)

noncomputable def partialMapCheck (ms : List Move) (raw : List Sig) (T : Sig)
    (base : List Sig) (G d : Sig) : Bool :=
  properB G && eqF (movedWord ms d) one && generalMapCheck ms raw T base G

theorem partialMapSlice {ms raw T base G d L}
    (ok : partialMapCheck ms raw T base G d = true)
    (low : Lower true base G L) : Slice true raw T d L := by
  simp only [partialMapCheck,Bool.and_eq_true,eqF_eq,beq_iff_eq] at ok
  exact generalSlice ok.2 ok.1.2 (proper_of _ ok.1.1) low

def partialEssentialCheck (raw : List Sig) (T : Sig)
    (xs : List (Sig × Row × Row)) : Bool :=
  properB T && checkEssential T raw xs && decide (xs.map Prod.fst = raw)

theorem partialLower {raw T xs k}
    (ok : partialEssentialCheck raw T xs = true)
    (excluded : Impossible true T k raw.toFinset) : Lower true raw T (k+1) := by
  simp only [partialEssentialCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  have es := essential_ok ok.1.2
  rw [ok.2] at es
  exact lower_impossible (proper_of _ ok.1.1) (essential_plain ok.1.2).1
    (essential_plain ok.1.2).2 (fun a ha => es a (List.mem_toFinset.mpr ha)) excluded

theorem partialQuickLower {pools : Atlas → Nat → Nat → DynamicPools} {g r s xs}
    (ready : DynamicReady pools g r s)
    (good : ∀ k ≤ top g, ∀ i < count g k, quickDynamicCheckRow pools g k i = true)
    (ok : partialEssentialCheck (roots g) (target g) xs = true)
    (counted : 0 < count g (top g))
    (root : vals g (top g) 0 = roots g) :
    Lower true (roots g) (target g) (top g+1) := by
  apply partialLower ok
  have ex := quickDynamicChecked ready (top g) good 0 counted
  rw [root] at ex
  exact ex

theorem partialTerminalLower {raw T xs depth bits info k cutDomain cutBound}
    (ok : partialEssentialCheck raw T xs = true)
    (slice : Slice true raw T (cutDomain (infoCut info)) (cutBound (infoCut info)))
    (nd : raw.Nodup)
    (test : terminalTest raw raw depth bits info k cutDomain cutBound = true) :
    Lower true raw T (k+1) :=
  partialLower ok (terminalTest_sound slice nd test)
def weakTerminalWitnesses (raw : List Sig) (pairs : List (Nat × Nat)) : List (Sig × Row × Row) :=
  (raw.zip pairs).map fun (w,r,s) => (w,Fin.ofNat 512 r,Fin.ofNat 512 s)

theorem weakTerminalLower {raw T xs j} (info : Nat)
    (essential : partialEssentialCheck raw T xs = true)
    (fixed : partialFixedCheck raw T j = true) (nd : raw.Nodup)
    (test : terminalTest raw raw 0 0 info 9 (fun _ => cfDomain j) (fun _ => cfBound j) = true) :
    Lower true raw T 10 :=
  partialTerminalLower (depth:=0) (bits:=0) (info:=info) (k:=9)
    (cutDomain:=fun _ => cfDomain j) (cutBound:=fun _ => cfBound j)
    essential (partialFixedSlice fixed) nd test

def p10an002Roots : List Sig := [0xa0a0a0a0a0a0a0a0, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000].map repeated64
def p10an002Target : Sig := repeated64 0xfce0e0c0ece0c080

theorem p10an002Low : Lower true p10an002Roots p10an002Target 10 :=
  weakTerminalLower (j:=418) (xs:=weakTerminalWitnesses p10an002Roots [(6,7), (5,7), (10,14), (6,14), (5,21), (6,38)]) 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def p10an012Roots : List Sig := [0xaaaaaaaaaaaaaaaa, 0xc0c0c0c0c0c0c0c0, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000].map repeated64
def p10an012Target : Sig := repeated64 0xfae0eac0e0e0c080

theorem p10an012Low : Lower true p10an012Roots p10an012Target 10 :=
  weakTerminalLower (j:=418) (xs:=weakTerminalWitnesses p10an012Roots [(6,7), (5,7), (17,21), (6,14), (5,21), (6,38)]) 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def p10an014Roots : List Sig := [0xaaaaaaaaaaaaaaaa, 0xcccc0000cccc0000, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000].map repeated64
def p10an014Target : Sig := repeated64 0xfee8aa00ece00000

theorem p10an014Low : Lower true p10an014Roots p10an014Target 10 :=
  weakTerminalLower (j:=420) (xs:=weakTerminalWitnesses p10an014Roots [(20,21), (20,22), (17,21), (18,26), (5,21), (9,41)]) 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def p10na014Roots : List Sig := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xcccc0000cccc0000, 0xffffffff00000000].map repeated64
def p10na014Target : Sig := repeated64 0xeec8eac0ccc0c080

theorem p10na014Low : Lower true p10na014Roots p10na014Target 10 :=
  weakTerminalLower (j:=417) (xs:=weakTerminalWitnesses p10na014Roots [(6,7), (5,7), (3,7), (6,14), (6,22), (6,38)]) 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def p10na015Roots : List Sig := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xcccccccc00000000].map repeated64
def p10na015Target : Sig := repeated64 0xece8c8c0ece0c080

theorem p10na015Low : Lower true p10na015Roots p10na015Target 10 :=
  weakTerminalLower (j:=417) (xs:=weakTerminalWitnesses p10na015Roots [(6,7), (5,7), (3,7), (6,14), (5,21), (6,38)]) 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def p10or145Roots : List Sig := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff00000000, 0xffffffff00000000].map repeated64
def p10or145Target : Sig := repeated64 0xfee8eac0ece0ece0

theorem p10or145Low : Lower true p10or145Roots p10or145Target 10 :=
  weakTerminalLower (j:=420) (xs:=weakTerminalWitnesses p10or145Roots [(4,5), (4,6), (1,5), (2,10), (35,51), (3,51)]) 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def repeatWord (v : Nat) : Sig := BitVec.ofNat 512 (v * 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001)
def selectedCutWords : Nat → Nat
  | 0 => 0x552a0a0a0a000000000100000000a0a0a0a020a0a0a0a000000002000000000a0a0a0a2505050500000000020000000050505050205050505000000002000000000505050520000a0a00000a0a040a0a00000a0a0000100000a0a00000a0a2505000005050000020000505000005050105050000050500002a000a000a000a000100a000a000a000a020a000a000a000a002000a000a000a000a2500050005000500020050005000500050105000500050005002888888880000000020000000088888888222222222000000001000000002222222224444444400000000400000000444444442111111110000000028888000088880000200008888000088882222200002222000010000222200002222144440000444400002000044440000444421111000011110000288008800880088002008800880088008822200220022002200100220022002200221440044004400440020044004400440044211001100110011004080808080808080822020202020202020102020202020202022404040404040404010404040404040404210101010101010107ffff000000000000400000000ffff000030000ffff000000003000000000000ffff5ff00ff0000000000500000000ff00ff00500ff00ff0000000050000000000ff00ff5ff000000ff00000030000ff000000ff00500ff000000ff00003000000ff000000ff5f0f0f0f000000000500000000f0f0f0f050f0f0f0f000000002000000000f0f0f0f3f0f00000f0f0000060000f0f00000f0f050f0f00000f0f0000200000f0f00000f0f5f000f000f000f000500f000f000f000f030f000f000f000f003000f000f000f000f5cccccccc00000000500000000cccccccc53333333300000000200000000333333333cccc0000cccc000060000cccc0000cccc53333000033330000200003333000033333cc00cc00cc00cc00600cc00cc00cc00cc53300330033003300200330033003300333c0c0c0c0c0c0c0c050c0c0c0c0c0c0c0c53030303030303030203030303030303035aaaaaaaa00000000500000000aaaaaaaa55555555500000000500000000555555555aaaa0000aaaa000030000aaaa0000aaaa55555000055550000300005555000055555aa00aa00aa00aa00500aa00aa00aa00aa55500550055005500300550055005500553a0a0a0a0a0a0a0a050a0a0a0a0a0a0a0a6505050505050505020505050505050505588888888888888883222222222222222254444444444444444311111111111111118ffffffff000000009ffff0000ffff00008ff00ff00ff00ff009f0f0f0f0f0f0f0f09cccccccccccccccc8aaaaaaaaaaaaaaaa800000000ffffffff70000ffff0000ffff800ff00ff00ff00ff60f0f0f0f0f0f0f0f6333333333333333385555555555555555
  | 1 => 0xbbbbbbbbbbbbbbbbaffff0f0fffff0f0faffff3333ffff3333acfcfcfcfcfcfcfcfaf3f3f3f3f3f3f3f3aaaffaaffaaffaaffaff55ff55ff55ff55accffccffccffccffaf5f5f5f5f5f5f5f5bffff0000ffffffffbffffffff55555555bffffffff00ff00ffbffff5555ffff5555bffff00ffffff00ffbf0fff0fff0fff0ffbddddddddddddddddbfffffffff0f0f0f0bffffffffccccccccbffffffffff00ff00bffffffffaaaaaaaabffffff00ffffff00bffffaaaaffffaaaabfffff0f0fffff0f0bffffccccffffccccbffccffccffccffccbfafafafafafafafabfcfcfcfcfcfcfcfcbfff0fff0fff0fff0beeeeeeeeeeeeeeee2ff00000000000000200000000ff00000020000ff00000000001000000000000ff00400ff00000000000020000000000ff00001000000ff00000000200000000000000ff2f0f0000000000000100000000f0f0000020000f0f0000000002000000000000f0f040f0f0000000000001000000000f0f0000100000f0f000000002f000f00000000000200000000f000f000200f000f00000000040000000000f000f020f000f00000000001000000000f000f002000f000f000000002f0000000f000000020000f0000000f000100f0000000f000002000000f0000000f020f0000000f000000100000f0000000f002000f0000000f00002cccc000000000000100000000cccc000020000cccc000000002000000000000cccc4333300000000000010000000033330000100003333000000002cc00cc0000000000100000000cc00cc00200cc00cc0000000020000000000cc00cc2330033000000000020000000033003300200330033000000002000000000033003320000cc000000cc00200cc000000cc00002000000cc000000cc433000000330000001000033000000330010033000000330000200000000c0c0c0c040c0c0c0c000000001000000000c0c0c0c43030303000000000100000000303030301030303030000000020000c0c00000c0c020c0c00000c0c0000200000c0c00000c0c23030000030300000200003030000030302030300000303000020000030300000303200c000c000c000c020c000c000c000c002000c000c000c000c4300030003000300010030003000300030103000300030003002aaaa000000000000200000000aaaa000020000aaaa000000001000000000000aaaa45555000000000000200000000555500001000055550000000020000000000005555400000000aa00aa00400aa00aa0000000020000000000aa00aa455005500000000002000000005500550010055005500000000200000000005500552aa000000aa00000020000aa000000aa00200aa000000aa00001000000aa000000aa255000000550000001000055000000550010055000000550000200000055
  | 2 => 0xaffffffffffff0000affaaffaaffaaffaaaf0f0f0f0ffffffffaccccccccffffffffaf0f0fffff0f0ffffaccccffffccccffffaff00ff00ffffffffaaaaaaaaaffffffffaff00ffffff00ffffaaaaaffffaaaaffffa0000ffffffffffffa0f0f0f0fffffffffa33333333ffffffffa0f0fffff0f0fffffa3333ffff3333ffffa3f3f3f3f3f3f3f3fa00ff00ffffffffffa55555555ffffffffa00ffffff00ffffffa5555ffff5555ffffa55ff55ff55ff55ffa5f5f5f5f5f5f5f5fa33ff33ff33ff33ffa0fff0fff0fff0fffa7777777777777777affffffff0000ffffaff0fff0fff0fff0fa
  | _ => 0
def selectedCut (j : Nat) : Nat × Nat :=
  (packedAt selectedCutWords (68*j) 64, packedAt selectedCutWords (68*j+64) 4)
def rLengths (word : Nat → Nat) (off width : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rLengths word off width n + packedAt word (off+n*width) width

def rStart (word : Nat → Nat) (loff lw poff pw block : Nat) : Nat :=
  8*(packedAt word (poff+(block/16)*pw) pw + 3*(block %16) +
    rLengths word (loff+(block/16)*16*lw) lw (block %16))

def rBit (word : Nat → Nat) (freq state pos : Nat) : Bool × Nat × Nat :=
  if freq=1024 then (true,state,pos) else
  let rem := state %1024
  let one := !(rem<1024-freq)
  let f := if one then freq else 1024-freq
  let start := if one then 1024-freq else 0
  let next := f*(state/1024)+(rem-start)
  if next<65536 then
    let v := next*256+packedAt word pos 8
    if v<65536 then (one,v*256+packedAt word (pos+8) 8,pos+16) else (one,v,pos+8)
  else (one,next,pos)

def rRow (word : Nat → Nat) (foff : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0,_,state,pos,bits => (bits,state,pos)
  | n+1,j,state,pos,bits =>
    let v := rBit word (packedAt word (foff+11*j) 11) state pos
    rRow word foff n (j+1) v.2.1 v.2.2 (bits+(if v.1 then 1 <<< j else 0))

def rGroup (word : Nat → Nat) (foff cols : Nat) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,state,pos =>
    let row := rRow word foff cols 0 state pos 0
    row.1 :: rGroup word foff cols n row.2.1 row.2.2

def rSpecs (word : Nat → Nat) (off width count cap mask : Nat) : List (Nat × Nat) :=
  (selectLive mask (List.range count)).map fun j =>
    let code := packedAt word (off+j*width) width
    (code %512%cap,code/512)

theorem rSpecs_cut_lt {word off width count cap mask p} (hc : 0 < cap)
    (hp : p ∈ rSpecs word off width count cap mask) : p.1 < cap := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  exact Nat.mod_lt _ hc

abbrev RansLayout := Nat × Nat × Nat × Nat × Nat × Nat

def rLayout (packet : Nat) : RansLayout :=
  (packet % 65536, (packet >>> 16) % 4096, (packet >>> 28) % 16777216,
    (packet >>> 52) % 32, (packet >>> 57) % 32, (packet >>> 62) % 32)

def rLayoutOffsets (size : Nat) (layout : RansLayout) : Nat × Nat × Nat :=
  let (rows, cols, lengths, lengthWidth, prefixWidth, _) := layout
  let frames := (rows+size-1)/size
  let prefixOffset := lengths+frames*lengthWidth
  let freq := prefixOffset+((frames+15)/16)*prefixWidth
  (prefixOffset,freq,freq+11*cols)

def rRawFrame (word : Nat → Nat) (layout : RansLayout) (size block : Nat) : List Nat :=
  let (rows, cols, lengths, lengthWidth, prefixWidth, _) := layout
  let (prefixOffset, freq, _) := rLayoutOffsets size layout
  let pos := rStart word lengths lengthWidth prefixOffset prefixWidth block
  rGroup word freq cols (min size (rows-block*size)) (packedAt word pos 24) (pos+24)

def rFrame (words : Nat → Nat → Nat) (metadata : Nat → Nat) (size k : Nat) : Nat → List Nat
  | 0 => rRawFrame (words k) (rLayout (metadata k)) size 0
  | n+1 => rRawFrame (words k) (rLayout (metadata k)) size (Nat.succ n)

def ransSpecs (words : Nat → Nat → Nat) (metadata : Nat → Nat) (size cap k i : Nat) : List (Nat × Nat) :=
  let layout := rLayout (metadata k)
  let (_, cols, _, _, _, specWidth) := layout
  let specOffset := (rLayoutOffsets size layout).2.2
  let mask := (rFrame words metadata size k (i/size)).getD (i%size) 0
  rSpecs (words k) specOffset specWidth cols cap mask

theorem ransSpecs_cut_lt {words metadata size cap k i p} (hc : 0 < cap)
    (hp : p ∈ ransSpecs words metadata size cap k i) : p.1 < cap :=
  rSpecs_cut_lt hc hp

def mainPoolWords : Nat → Nat → Nat
  | 12, 0 => 0x39f9b97938f8b87837f7b77736f6b67635f5b57520040080100200400801002004008010020040080100200400801000010000
  | 11, 0 => 0x8220480a007f1e67881601a147d1f07b9c8719c4701b86c1aa049fe7e9f87b1e0759d4729c26f1a8791ce6f9b66b88e0300a735c2005c86edb36d5cd6b5a973dbf6ddb16edb971dc16bdbd6adc5728140400e0b41682d05a0b41682d05a0b42c8590b21642c8590b21642c8590b21644308610c2184308610c2184308610c2c8590b21642c8590df1be42c9c1382c8590b219137a6f4de9ea3d47a8f521642c90d21a9c590b217ab2174f00200134fe352a829f4e7f8bad06c35cdd4f5882a97fbb45bd2691afab9f8aaca9c038353a4fea890887a09d91e29099d812d94402efcddf4855287c052240b6d1d89c48458d7a042365b153e99ce19e92e36a673e7998c299e123744086db6fdaa2769b3540773a86d5b41fe7c3eb74cd5d7ac48a557bdd03cb86f023f69ea
  | 10, 0 => 0xd81a3346989da2deed37e892ce668f82cf93cdde0f89d317bc0be0cafa4fbd0334441f5e66ff5eea1f4420227dfe69ff91f5565e97e6ab2f54622c7acc51158a4a204e85359ff36f6255c370f989a650e445af344f58d4e5e610c4fbadac75c423116b9ec4966c5382e3f376aaed2d694fad7d39fab6195a9546d2cbe35d87795bbdec5f002d5d0f4147389dd87d7cc31a61cc38fc364592045906ce5078f888a2cd32e75c18bb0598e4ab911a38697b36a8744a9ba35f2fac6f5f50ffa1cff20430da2f2bcda46f0e10d4cd120dfb0c99f048f81130ae9e3bc3fe8b155a5cd7c90c9ec257f73559c93fdcfb12edfa29700ee04601c7d6afa3fe4b38a36d1d98882c9a59ad424ed72cdd93b1ec831d37522543015718e1e36ea346b6992ca8d4077052a9387f8dda28fb8d0103912fd7e52fdc81b57102a8566c087f71d9d176babf8c22728e6bb31673ba526d2e90cad66fc5e5128fcaf87ebc8044578d5f38f695d632a2055ff3cd9e25b04ec8e097099a9067d5b38472405bfc52ba599d9bd6c9e114a22202d3461bba03e74e8eebdfaffc2097aa7fe107bef9142387f2e455424db3dacf9bb3cb00ed536abf55989850c0f2027b18eb47336efc72ee0e9f294a8fe7408c0e4b4164f7ef747b2c46b5dcfc2df3b4ea49ce4582e8f74c67bfcdf42743dbe4a3d37736d60ea4979ee153945f80968c840502ef48df11fece8feedf5740aca9bbcb0a9def275ab18b2919a8fdae38ad1432fa9fe087cc537d1347b57c003509a30e1c7202a205bd8a1960092f4cd6f18c034b75c4286eb2c83fb42b2f92e4fa87f4a616cd3031a64855163efed6df4019c488b595f82a84f0730b97a859ceea87fe149902320e427c8d4683906c61a8206fa1cd78dad34a50a6b253665ff9bc05d7dc000be4f9f38f7795dac591f4533e95745ef90ddea76dea312131dbc8cff101ac5b8ea5346a80818aeeb5824c8ccdf70d4db663886b9f939256ae4060163b38d5f3433ecc8c8ff249b5e00510dfd2055561b3df85fcf0e0c80c329f500b6df139cf641c301eb437eb0f0beb5cc85b1639f0c6d89fd3d64bcedec5a1bae6b30c196c01915f02715d049365633437226313c2eba387c711a9fc6f0dd8c03099fb2aa543b263f734f00fec10825eb42e99ebd280df2972013841d0d95cbb47d1a67bfaacd8f2b7a3763d9be20f88dd85d4f58c031b404d128eb6e274efa66a4408e8a514040944726869ac1358e441384dac84d05e07ddaaeff19680902913f117d57706fbed4e5ad4f24befdea1ee77ed9d9148fd510d912c5333b457adca3d802a0c67a15b72a4c760393669b926e6f7dfe0dc67bf7543e295a8f4156dd34c637d50471ddc78a881e9f112d1f2f46bae7d5dd37b6f8d7d70fc65d4c89644f98227a457e4e2fc359e4c7a44b18f91d176b54bee1ea402d0ce
  | 10, 1 => 0xa472adf32403f8674b432b94893eca2f10b071593ddd85e2560ccd57ff0cf1c8169f042a30d698fafe893115dcabffef8ded2b8cb8252d68b6830163c5730023ace560253eef6cee9c7876146e270593a3896423501b263243af584532f0f102b0094c69c7a25e038918c8129ff0d13c64f64526c8a03d1e8d82d44c890b8efd304f10fab647479c96d4a468e1067c391a8ed7b59f5bfa66ea76fdcf4ae74135c1180fa1400bbe409bbe39baa9a3354cf3b0dd9ead6605824efcd083c043f4d946e6189b9c5b0b0603f1f7108c3b6ccb6969e6dcd0b2f32c0cf99e9597f57dbeab54e09ceecd77d4c5531c45aa259eef790affda2a41293a2bae090098eed75eaccf8f5c32bffa7da4b17ff27006b4273e97ee4c79cdcacbe909ba996c5efe2c1a75b63216f00c59f359cde2b57fa7b0a724c6fd80493059bc58d3e2985d1993b55c15cf5f7be50a0705ab9a4f6d6edc2313c95ad212836cb8cd07977955c152e744566c2b1337e0413e02d05977b890f5a4ff57a95cbedf25e583c85fd07acc90bdb6f1cfc4273f1975f85fc8aeef62c74832805b1af1ef4c99f0dc0cfa8a6a2a84f5311e9a1dace472540aec691a55646e217d416aebbff95363add2d5852eec84f37094c6ad8ea2622dcf6ebe210eb642e9999afefba0773c6aba9f177cac925b1b35e265792b151d9b6ed85173692d4b8eac299d64c6a531fa75e891c2848628743b5bc0cb26ffef2034b3443f7ae7c269bdda72a1b51ae186b62201ff5f220fcb3250c340bdad79c057eca054d5ac88d575f233194d592c2893ef2953b538ee386f32fffb57d121d48f61e6556a0c2b03076ea87dc4898c20da1dad7040d2e1d20317d0bbf7f811092b69a446e8aa1990a4b98d24b2872ee2449b35b4f00124378989d25236eea4b0030f729fdea597491a18fdf7d406d1ed05d4dbc734720269f1b18be6c48b6356b3c1725463eba6520de22e6ac0c93f9e95bd37726d108f5aca8d04172e3b6bcaf7e2c75bd40ff7e6083976d613a670eabee5eaf9f470a911449f6f9824bfaf6d890485df8b663a449f979b386542282b2756d377a5957c672a64db267dbd2848b26b432feda3ecab44f8ea0a9885221c2a725dbab62de95b0f992f1b0829e6cab544791b489d65743d2103cd33279d270ea068e63350a9a738161d9be40a1086b92b9c5c4d49a71848e6783b6b3719f7d298f5d82a405b7f4aa1208ad2c2749cbeb4495f50ef05f582a6411b089f95043fd11c897e358d133d28b41f780563a2ecc98bb5746ed2b47ceab974ee6f2531f32741e57a94ead020ba18da401a90f74c68fdc7bc99855813dbbbb6484edb5e02af1bb0767771a9997bf5c33aa23320457cb08ccb70f184c54ce88d823a6d3fa333993fed177519daf59e728d7a0f5802c9a83fa4733488f8db33cb923cb2ee1f8144d419
  | 10, 2 => 0x73787e727e797c7e727e91958983a321348b04f8d380671f4473903e4eb9afe873ebab978fb360cd59117b12eaf3d9acfbc8dbc3a16a6da74f3e0bd9bb9c88b85f23b10fa91a02c4f002de140fd0e7fd91b1c82575be38b75f5ce61f2dd00c81ae846da1140546dfb9e2c1376feef40c3a7f431c5f87a514b9bf29eaf6f58a9eaf4b80dad2aa654cb2c5441fdd677cb40f6c0b29f59fe70ecffe6a90f6176be0f17ee57961a2a183aa77bf6fca18652a7fddd9ec8935512a89e24e52d21888a1022dccc4e26a1705b7a337cb31c5da67ce9f1a0139226afbc77ecc9887a3ef6fdf2f4000075b65b3a594541f45823be0d27ea982acac0dc500a0c02649d53380f99c1359fa177b58440a421b951fd5ab7b32af7c74ecb8ac8c3fa49ad1c5c7145d4ab98cfe1a18a631030ec9c9b6fea0e56a5061e9344bf42cc11a54edeaf25d1c1706c72edd9a800b9748171cc3cdf4f73e09a4c1cd3224a1bd54cd2fbfdad4155a4a492d7d6ac8b05ccecb139ea1343baff19738459c1d5853c00b2073c9e87910fb04c7a9fb947ecee61d197bc6bfeb2e6aecde090c71025404783b5a9aaac0c00bc0e30666dd1eeeb537fcc682e30314d089450eace361edf630cf096732006c22f4a102f681043cf5c2563aa07d81f772092b66d524d185aacf7d1777ecae724f069156d2311ffa2b934f6a9d2ff16985a72fa3d275a9a129c1fa8932d959f63d3e61df66e9bccba3389402ed3fc901a6c06cf39615a068d34af5af7f0f15b5adc8a272be6f63323d330c7dd60c0f751bab14cc7c4563bb3b454c70b1ba55914fb3133ad4ae5642b44719f39a2c30ba01c4ddf73ddb067d4a229809d4818d01c1ee000107a363eeeeb19b486d565ee7f4e9a30f8afb20b289b1ca1eee52dbbed7a2527108dfc3599291d34843c0bec8a3e6fc55ca84fcbd45b727693ded025de8fc85109817c17740a6a2e38dcd892ecccfd129b175e235c08e2c38e33147af6033fc1a92713cb7ab7aa3e14e0aa5b2350cb0c987d33bab8d6f85fc853bd843611afb9376779cad60761743096331ab1b8a9825a5eac5364e09e233e0ef5f2fbd8a2454a2f677338148d04ee076ef13bae8c6a6f917010dcaaa8177914c6fd69d9aa17306d1dbba02b2899b50cfe565fc6e22c5128c621d0e12edcfbc5254b5ea14b10aef594e461a914abd5cc036df418d643e5736094e68626b4702dbc5b8db73eed93ace1d6149ea05738c86f16ab92223a22bb35fa05605a1da611ff342d974978554e77bf32c00d411bc0838edd36bcb959e816d1529184b0e629de1c7b89e7b1ac03eee6afffbc6aef5592ddb01cd6a4933d9e4c913198b0434bac96632e58a4e819f1257f99ff8c0bb58e31369bb079fcf852e65b3d7f628a373772b096ddd0ca1a3a6016ddf83f884f5a170819f5c76cb56ad907c2d3f52f12e
  | 10, 3 => 0x1822fa5e63c9780ea1bc374678430840a40f015614bdd7b2eb5d4b866fad404405c0b2f49c938e6e03560739670021806c040e305a0440a7fcde0733fa7eaf99b004a822f104b401720c72063e17a8f15ae2c87b0f51e90156dcfc5f73e87cee105a82e7c4f19c48266d9019c33546088a1e63c101cf79e6401702fe5cdb91716d69a8b61802d55c7026854e6db427923ceb5bfb64506d8dbebf4020ff5ba3fa756d45f8b707e2f20dc2917fed5dcfb9b7004ddc4244432e79ba3f76dee3db9b766bae580c8167808504c1767b6d71070036f2de05402804007dca0da0500b0220240184700b0210440740e0010500600600c0180300600c0180300600c0180300600c0280500a0140280500a0140280500a020040080100200500a01a03406810020048090120240480901502a0540a81502e05c0b81a0340680e81d03a0740e81d03e07c0f81f044090120240480901202404e09c1502a0580bc1782f05e0bc188310620d01a0370720f01e03e07c0f81f0410881102304909612c2584b0961382704e09c144298560ac1602c05b0b616c2f05e0c0180300630ca1943586b0d61ac368700e01c83907a1042284508c11823c4788f124248490991382704e0b11662cc618e51de3bc7b90c24c4a0a29572d864ccc1ad38e784f09f042aa2be70004e78747876757b7b7a7487786f817f
  | 9, 0 => 0x9e2eadffe4488e751f843dbb5424c4d0ea15f58ffbb830c45ba2c4bbc14359d5a453852fe8427c170e105187b637ad07df48fba4c71614f8d403243df45f8b8562263638c85a9bbf596073f3f0512a5511f3cf3cfb324cce9ab964415a4c698ed60c5d4a6c01b63512ecfd939fbbce3ef4035c8044f9a66355cfb152fd81c9e2fbed5022371a0badc2b1d201824d2b6c44539b6920c5ce4bec28485e6936640a835747213abd545f385d50c5adcd6332313d2e1e4aa3fa6b36cc11007fb244a15490fed55af0e61aaa13bbf29f2d2645d109d342cd7c534e5c58bf7f1de0f3773f529d602bbb29005a97b66366feb9de176e03be538168a5ccd38b38ff1984bce90c4c42f93839bda7f90406b1997109f01639022327e997879397e5053fd4bf050e914d3b032acda880362afaa7dc0abf3fc0cea3c576ee91307fbd991fb104da1c8b36b42923a2f6964bdb4e278fffd01cd675b317aec0d1137c1b7e68508455b86a94c632c6bad7031c10a76f6f16f125371c99997a74999b5d68196d3eb686f270309d330bd013ed25c354305d9f6f85b062cddbc3a963ee21593a39b7e301113ab4bfdae242d2eb78baf17b206e62ea8990014b3652923973ff676f0587b9142ec2bb3b3f5d0b15a74a29f93f1a7e3c6791d48a4c3ea7af64fc14ed07dfceb1b57ec071c5ff0f9e9a50a39d80b19bfddb85305d1690b3b2071148f75ef2331983f519147d75abef948e00423fe6e1a2ff6c0cec9ab7bca9a12334bacf1600a89abe1deeb77bb1de0a8bb4af9cdeedf1d5f7dd1978eec54cb367c386d018d9eb986dc83bd9546d0cfa4a90c025f269bfcbe26ba18927e3fdf02a93f277b58819f35d09fc4a31287cf5bf4fbfea480083069dd25b5201d1629aa6d1810e278048ef88d37615099e326a1e8a2f29eb435686f4731cdb4a3dee0a2621207157235770ef380c42d1310aa86316e6cd3c870e22a49cad1ed790934e0903adf9fec7a785437ac693ef63697e87a700f80540b9e0583901ffb907e88e1799f542c280300a4380de88d9cc342f6ee28a8a6144a22c860ca8b1cbec115522a6791650f8155f5424d60feb55091a6331e71c811244c80ace1442ec067657d095da09f2e603bfcf12ccf4dee7bc9c53ac4cc01aa3ab5aba1ef29df7ef216a39f854c5a38ed5417ac1ac145be13471dc2e4035a483e37b66f3cc2097d5a708f864ec16b34c9e1b5244b0c2b429f7f4727425c5262efd9dfe26c5cbfba2a4395d3dbfe8a1a303e5912a39279966d5339ea104b6d57d0e7dfce0f38ee7ad514486f55e396275c249f7d007e93f673e318ae9ca59d75c4b007c11b5c61b2c533d9400083ff56578559c00fd16a0647a2935d7e81129095661a67f90ff8baeed620e1d0ba531a15e93dc0ab2c3ae67b034193ec9ee96dda8f38e2cb782b794811e5ba368cbf2
  | 9, 1 => 0x2e4a55eef496cb88e99b134719cc7334348a53a5b78aaec0cc0488884b5d5f71ac80d9ad3902608ac62dab14cd668dc086ee509afc8f5ffcd1487cf7df8fd27ce6e8626fec87882cfdc2103b175f163719e3d0d4f2b06d1d883e0af325f823e9fb891273f8d7013dc299bd57d4dd79b87bff6fea4d0b7c905d33aa391943363ff900f34e9b76f99262b7fdd6a44871d1fb177d2acaf64b0b8b9ccf0d134ed3f75340fbcff5ecb1a84edf6dd0829fcb0c16306fa41a26d5f1f2b9dde92ed7f84a025719a405791eb375af467862aa4baee2bd3d341e2956c6884c2041ba973100679e86f31f40e415ca865ed5e318a37ea0cfcf3d1a4c562599735a884dd6ff28698d9ef197e806b3e0c69fe017ae9367a8f418bbaec2b701796de6823bd079086170ef55e79c6ec85a3465520d6fb55b8f6a70a67aa507f401836b32d133792c0a2850fc86b6cbce21df0c8504eb7c5e019af6f261508fec23fda5bbb1078806cc70e673bca92c391ed8e303f1237ef98b481eb8a6bb0827cb0775b94c0df7afc4384abe2e2de3f16bc2c0e84159e6d0c0671e1a7e284846a50d63f65d0828fd0391a791a2d8d8267dd517ee56d30d44478c04db3a4bb6fcfda5a8fe794b95e0ab7b378040a91c8925e8f96f8ad6addf9dac70ad5652c9e4f0bc8b1a22b1491004f986b73a0bcbad474665ba7b252798dc1bb33c06c174827d3b3e9b5893c70b9c6165d1267b82f651ae18e6672b3abfa2191676f65864c1f06373ec40d26b3e45066d77914c2ce10cd781d8aeb6ee790659128e1c24acfdc4aab50b31a97fbf26d3b6032e8c2054a4d726deb537365724b0f8e1e0f27c72e66003f70c44ff9ed7a73c72dd079971235abd9f58a88bd20129178be5fac995a0d0be2c3ac704707c47008511c57e521073b71a5509ac3c2c8cf6789b3e2ec4923ef0b919350f590792372c2e7a3c8b5003c480672c423fd4d93ef8acf8b7c75ca2e6a6fac7fbd8c7e194d5d8dd152ec296dc714f888517d8bc10df3c64ee1d421f4953ca3f894e796744ffb55be30b89c09778ce74c436c1340d862299eaa7d0f81b309149a700c2609e56918fd44e914aed723664c3fcec2ab337c492c6c6317852e575e951377fdcb1eb300d71b394f2168b7f892bba758cefb3fa42eeb981bb1da743577c5c2f9ad2a5226c662e4f7c4304554c932f8bdf836e019a6c0caa3fdc6b55ba27336ae4dc7cc326d819fad060aca876d6b2719797ecc4ced9cc020eb7532507e161425833340c03cb99bb51dc6999ad73de7f8c3924b66a3aa1cc4f40d419dc75f7ec0c72961ca63554704c773e9efe9b4a4a93a17dd1d7844f69d28d953c2d07bae24a70d217020c020380e9b176fdb21fae79ee7fceb4cb5226cbed39b7e6a44b5071cbe64296a452d8b27a8a8e0415c20b3577f5f64cbcdbd8e306ba0e081047
  | 9, 2 => 0x8853b8ba01c91556a18a0af401a39c15f7feffff855fd562dafd8df8b604f0772ebf27201dc507a97c02b5cf90eb64aeb0b589ba14ac09760d04240f0d6cd1defb697ee1eaba496389107faaf96e8ef32b0adfe902ede00bf6843ef9ed42eeb43a18038ecb41b90d01886909a164565f6f5ef0dce24b3ce7556e4f2e03d77629903f04057ebcecb579e28558fd9700fbc68fcbf5bf963982673fdc63745b3aa2ed7150a70c26bcf3e835bcdcd7537f4bc8bb2878ac2ccb46dd017fd76b096ac68bfe048c860cb91d90bb3f198a996d1858baa29f8d06e6bdffc725d4ffae6dc6ab21416e3f0e0955eee7720efc6400f5ee93939589e6bac80797f7260688e3762e703d882190c5617dafc619101f438564bdb87eac89b27e13f26c0a224bb0cb783544a7ac459b4dc1019665d3e939dbc37d56e7bc34728bada279e420793f80ab2d4aed89a5a4f35ffae7cd2a9be9ddd95ef55862bc77d519dd9b410f775ab7d33c26d44a52855c979ad0a3167038476821c68fa56983c74581cf6e060c013d1481e42a5f51618e472e2ecbdbf83f8a199905309e38ce375a8f165f309cc8f7eb0c4326d0806133976c806552aee43c6d2f9a725d838de050425a12260a2467fde9f55b512ee0d3146b1d10b79957cf15e8e49013db29ec5438860acd08129e5dd02c9445086b6211e542b6a130d04564a31f0b203ea5d3c531bea055d18f4be7f0ed01493973cf4adf0023873af76d7d82d51f64fb4ca1cb052028d1c12757909bc55a5e96104874dfb5dc9d2fcb8f98268a89d1b0a96182c275a56e48fc7d2b64f2b56cc1ca2cd0a31bdb33e24d48a29f213643210d6993b31a475692e2fbf95b9029a1fa602fbbd6218248f9080d90e39593d1a8efd74118861c5ee2b4fa203bc70cfafa6f4133d071e1e0033967c4837c98abd7a56e4e78f1bab06caec3e4af0ccc401c4721c1dbc0ab71472335e63dbf7e5955855f0c50b665daea31635609407003bdfed661cd2bacf931f33307140388cedc217fff0c12488e42141d68d6c4cba5504f042c43735314dc2216180a821df2f9564f6510c270d42306c6913a90947d1f5f1281df0adb55f6da39d95289242d511126a9eafec303ac7871ec7bc8b156e0acd547be04cd905d2f31ed93adb4c9b0b73f64cb37702603ee425d9c1f1209a08d87f9cfcdc476f05c3428f2fea88a94c55c88ad4c360a717be41893ad2e7fa37d526d78b738a9fa0afec3a0f8a7605e64f2e746fe0b3cd0788b27c853dce5257e77655928fbd445d783fadfde1049f10bc97e195c4e7eed2b96a0675421577501296ec0766044d3943da846ec75a53557a7a2e4769c33460016d9190acd1b16533eb4d8231ad37f837705cc3dd88a03e1c3b5bdc6e983071b0d4f86237947e8bb227cb4f7839ce49311e6c86133c0506e8e2c5ab913780db3e1
  | 9, 3 => 0xb2b6438cad9d7b687da9996b726d26dfca01b25ce1604e9f4ac4cf0ef0c7a2222abb5d1dc2999696e1ef365ba826bf164e3930b32231e0adc13c030b52d9e403f390eff1f7da9f50264ef87e572292d05af98b9b57c7a5186c8444e76ed215d341eca3971e15f773834c81bf8b48ece9e0a2a26f9ccba1b7c69ee3ddd6218bec82962d40afd03d4086e4bd1238096d335f261860a70de0cf75ff065daa3f4d6d46b1dc60fcd62e89cfbe08f0e904d02d94ea80d58bd351dd3df0adeea97e43573101bed7a7eac454162de2e6ed20879856ba92169aded903498041190997bf3efa5ffad28941574c9cd95aa1ffbd3dae33ccf7b61b33a1f3ff2dc84767f6ed2fa3ec81dd53e71fd84ca3d2a7acbbdd4ba00b4fc8ced947a286540aa85f385f4f5e394ebdb6355c0724b57f252075a244d8dfe4321ef17c68a7e3e038e81547ec094094cd207335ebbc3ad67cd0b57598295049006cac4b196fa254376c9c8e40fb3726639f6954bca87eada4e205eb9064dcca452bec52898d1e07b15e20820b691a813a01ecefd56646f55adc83752731a7d1bb4a8a092561f8580abb6a5661fd1f7da4369d4c52a8ecf3ca08d7c2f0075d5a29390814f4d033933a5eb42c97ab41374bfc94da5bf1cc1b286bb50bfe4885053c15b7db4010f8431539d7bb71cb47dc95cd0a396a01f142168f1315f4be4f6d3e792e4a91a73395cca0cf8164055dc2eb0a0445426f34f4e5df20908d07d6bc8ea82b9ac0989a7b7a66fe9469d469a69deab57bb5a2d74c5af4c767baf9a307767115656467c4d1076aa6bd1270f18437652e88ef7c55184c0259ffd5645d8c7817ec510f4d522241d6840a6ffcb3a4dc883a45bb358cb8034434a1cc16dc333900d1570134042b775ff3698b08c4a2be2b5c931bdd78ecaf47c9e0027204f2b6b560c1d91157404b5736eadfe2918cb8e2f804abf7b209ee9e64c20cbadad03748a2f6a2fd897ac82e85376bfc63982ce6061e6690529a07cf29591ff9faf10641fca32b79852db6c33673cf8fcd16a6557b8afe4cb8e63ac9322f17908dea0ea7e465e1960d323babd23770088baebd4a262100fbe8c3e7efaa1d241bea72625f39f83ee10245d10f3aa92494c0105a6eeaa1ad50c9ac0f0c348d029d2cf70a50b69977bd592919af64594391e28892a7a5ecbd3fb9e6d0bac506d901facb83ab579903c959a93c95a6a8590c9929fbfa3a52cc5345e2c59ed3ec53b4b131d2730c627afcfcb3229e8de86dec88da4194107aae183fe9634a5b50f7db3b72d996994b0c876b60cb105f342662d68b9c1c16ca94423f315979f1edc2b7ff4a6ecb0da0d7e3b1cb957cf06d77383e91f67df4da7a14bc21285f569657770514776df101977e40f22b7e68a726f3b479967d50dfb462b172157f7e22f1677744b97aaa52280b02a3c477bd1649
  | 9, 4 => 0xf929eec0503d7e60bf7417db601d6db52cfba8f266b93257fda16239c1e540f8e303f5e22dab6eb524311b9e83580bd726970b2c19399dcd73eb458b217b6332536cb7b23aa91c9ff137105f23b327c6288d158b9b1154d3c683aeffd2ea20c4a3c0f44cf065ee41e70b7a6a26ddd6ec8221bd41b1fc3290fcbe16edd2547f8a4dd81b4e16dcd9a810af6ce01cbafbe9f3f6f99857f8fb4302eae0c3519556d1077936292ad37fbefde7f25d5573dffa5491cf7a210cb64d570e3bf7eec1018e4a23290a7bd7b6ee8d60a9f21992239e276033927cef6d15e158cbfd764483812516bb6574386e8e43e1530998615b2f598c0e964440bc74dfbf046aaa0d75c9c3ab51ff3dd396b5a54d055fbfde353c44e106dbf2bf28f3e794a0c86b0f8cf1f82581b6c4a39ae16a06aa85a5d59ce987792905898e8c8761e1ae0c092c5f29fda502b71d00bfb2edf523b4d7aaa95416ba1c00c5da8a4ad7d22e185b320cf6b7db32dcbea44eeab98b0a4b3ace7547452d7a957e6a0da1e1a6329dc441fbe567038f33ec953af2c736eeb052556cb1bd11d49d82852bf1a493f5dae8fdaaafdd41105de05e4094d4cc9bbf54f1584fb1955911d426221a93ed58c9ea83b866bef95fd39d3354981b1db0f4b24ff33232989c59c3a2879d2febc6fc5da25ce47256e3ebc5e746120de303a00c962cffc3a176dd42e28c5c8a81b29b6294ce7e7fa6832f6bc01ca56557f64020bc556c57628ee947d4e65e2c5c5d2dc3c3cb885d52dbf67b54d96300d98fbe4b7e9497395d6b1acde02562f1f9a7568d5a8bcdf2fde5afbffa08012f4782fb144c695daa432190e68e4e3ef42e9217441a6333212588859959ce71be48c5bb1a6d40bf4afcc720a9534100cc567dfab9b886fa4cf25fb708c17e4d61d2f858bf4e101a73026759e75684bf1d50360919a5aa22940e20f26de887f0a761ea314609b55e7ef2953db30d06907b0f3ca020223830c360662b488fbb27c57cb85168021ce3547dc4a2c495c005e5abe131248d9970915eef73c07c0b01c1a3b0f1bdee6fa56b34a11238188855c57334d329f3ea08de60562434727fb568a6c2ecf9abaff41172a245d28234be94daaa751b2fee2e2f173a1f443525f305b0d0c2072d4ef7b011803c6bc63ac1983f8711365bc7a161808cb2ef98ebd9922580d05354048028fa701734663afd6c1932e0ea84b958c840f8ca70a6cc6a3e8a68f43389864f9177c4c3880efc46da588a7efcc99a14db381aeabeaa08bda3028dd038a9f5fb021760f40c2d5aff68ef4e209bc1335e3ac8f121fdc5d642e48c7d7f81c436687641be11c077ef2f75480de67a1609ffaaa8f500108811aa4bbb57b484469e9f922e979186dcbb07b8149a33732a4ec411bd54bc2fd1c42bdcdc7822cf36d55c11f85e616dcf9686f5d38a347339d01e
  | 9, 5 => 0x231647a1c6c1b69e329ec23d42c2a92d877a9f0121348934adc9c924ef386cc3ade1d157378898b12b2bf6d703acfbff2feee6cb7013d2a129a324af3b13d8583b47a7564a6483120ad557afc49a33c2f03516530e9682d11b2f7f65e7a74408c1979d12e460fa86b708c41054ce310d377da23ca311361d9479fd6a12e2cf651e1014fcfe06ece39817450799daabc49532538661ce493278be851e312ce86ce2516db14717813233a59a8405d16291024f851a25d1e747fe0234d83cf897be3b6ef65929c0f68c83cbd98d88cde9d004875af57676f6cc5c93b81819b2639f0a9f584bdaf12e52a2a90d2dced5c4b6e259197bf1b1be430d1363b1ec6e27d9aaced6cdf2ea94afd71dacf0d0de574f288205fda031845484e9222931963474ef673f0fe3e847cf03247c0d781aebd46652224891c9547afc67d5a067708f33a2b7c8ac235ffe019890f8b22d947b6a2b95f75988ead43aaaca6bdc5603059fc114dd1c8edc90d3d95ee4a749415e6422e40ff3922de9714280d072151190765074d20ad7867cc957e8326a776ffadfea91050d50c61d80ba6d40ec4ac7b9846e5708ab7309a1e00dd4017b2a82bb6c3a72233162e546a03ddb5928faabe5240ee5158c78ece91979ee229f83c0750cba7599bc9e83727ee3acfb930e0d2df29007aa528b9da4b9448d1db9d97c2f4187bf00082a4e34b61a2602bc0809e1db66c0a7a26f0e06917a78b5c2890ae71f8a86af375ecf3c52f4deff7065ac8f83c611570c98ab32b80941cb7e3173cdbc115073d1922d937c7ccb029fe683daaa1519d8efdcfd4f8620d4c0ab883833feb4acc8f96b6c9908bc088714b11b2c473485678116b19d4c5ebab1b62b889227bd3ff7c442e3088b240beccf2642f71682cd61a8f6ad9a2c205695d9970bfc5446dc93bca83b414cc567a44d947312366188c90c7a1997f698b46b3ddf138a5a6b71f8bd23c6534cd711882608f26c17aff1a56fd78e823b127b94a05d647fdbc74d4d2606e634e682563f7009f9df4e08957fb49f37f085ef093f33a59efd3022f08b5620752638863e276ab811e1f00c94fe738c9ae1bf519d4a04aa82708b51b533048c9de781fd351dc8c6bc322f46815fb7ce86fbd3e3af2d35b3c61d1377099f0ba2463fecc6e5a3c2c5e2a793d8ad6521c55f42507ae03e32c0a629454e345f115374c7b63b880a8326d115dce92311c275042f465714b1aa648ae1513f1bb57ae6fd79ea86b2d7251b9e0d1125479bcbb0d0bda5aa9079cb6e261343be44430eb8972c399e9e32c3151c00e31d0916181d1e0d7e97858d80d032928896b35b40a1d9929346dfa9d7bc896f20ec46ddb7d986020c544d5e420e76009b7a278d944ba116392539dbd5ac1b30f1124ab7c27ac1fe25e1c4ea376d00f66c91007d295959db0628c6f87f23cf7292
  | 9, 6 => 0xbf2df3f96748e61296c8c23ef911548e88305b200acf23d3269521dcb53c3ca7fe00c13b263028dd5a77c463a6dc6508f13bd56d38466cbd2089097670551dc065514224606d03ece8832571679875b9bdc5872b21a0baf8ab1bec6d9fe749007c52de9492df82e02c9e5fe66e8258ddbaf27855de4630ba9300475b38fd5719d77efa2fc12533b4c2e9822b3283dd92f7d2ec2220e48568c38e32a59d89e1e329b0cf4ad1f8af09d625271c5c5918f13fd8933b9f9f2f0a1f0e5343b8a33ecd0c3319f223339d682b452ff27c3af4b2e051e40976230fa89b80bc91b8e716627cc70bf98ddee591956d605806e33b57bd1c81b6d4057f2eafe6fa950c1e3ef51ce21ed1019c92c6247c5d17d97aeee90208a894b48a1cbf15703cfadf19213be1ffcbb7bab07a49ba6bae75514d545403a7ee5755d940b229b942642bcd190afad4f4c315e3c9a3ea3f7360bd11c8732c3935772ec0c94f64e61480138e36bccfc9e1ef5d489300bcc87bb2f91be93fb0dd5f74f5eb9135cc2700e120397086a7acf49253850db0e6e0b3f0bc5c42345d8aa190e3b5d07837ec5ca3ce1eb756b2fc453cdda60472d21f0219f4561893daff4fc5cbcc0aecdc02854c19f59e71f77f6025ac7d5d6953aa77c0a714ebdf43868bd30aec5872232102f51489bec3a4ef4a9781dfbc73f4d1b603d178775fc2a31dd6139ed9a620a480dfe413031e374761f4ac9c643cab4fd23b49b8be8886e675889947c789e25656b39cac8706989bba0ea5619392e8f5880c7dceb3453d1b8ef96e54454d65e3d415fee1abec43f3f0b52041d1d094c4e659579421a7cbdf84209f444367ee28d1f0102117363f67ec6018427b9f92c8aa8624d7bbfec3791e7ebcdd342d1cbf8dc1f1f6f77697b71757e7cc1d6dfeff00aff0a69d85147038cfbba4f193bbdc988b7515cf54796e296f97dd65fceba398d7b656293aea6f4fb04f73d9d79db50706c10c3f35df04ab2886707c7cc59703c611dbbed5bf8079fa5a3a8d492729bd9ce12842122e79a88f325e9490f361186574d70d12708223c36dbaff2c9ec7317a18fa1e1abbdf32f6c0006a55b1a3fb4b0fd4652298b964e3a78bb267302228806802f6a3d2970d91b2cd20dff6f153193b3069a8313233bade143b5f016aab10ba17fdc1a3f3a8938aeb7bc5e3339e3a52c13b1dc93fbb0fa1e3352f9b089e35138a4f149a4af2889551803ae67ba3db6c4f6a679ee79762700497b25853eefa91a3be04157819ffc5a56791b1b8b1a125128594467f866a6b36a3ef483d8364578b94c9e275069f7c8a4b085f76a4855d9368708333727bf6bf04772421c97b2643a301e89ee2e2e012c2e095410f410299b46fb447b499587e15842feed77507b16018f7ee8515edb0e97f39cf9be485980a11248ec88d9cacb2fffcd0661c47b1da3
  | 9, 7 => 0x557ad034f26f361b96d143b157f9e26e12239dd09b66fc9661ecb4221d411169aa9d56b4de20e0e91bd7c0042f9426468fe1da7f838912d445eddf88ffe584d771282e1345ad7ac574374b760fc27ecb1458a54f8026565215359c475de9ae2241719a212200bcf96d5890a9b344f7a5618afd66a70fe77ee6ff4b654d1b89c46cd10595c06a368fd3adb0f495522c2bb659fd7a99e5ab2229027c45452df84aed0ccfee0155bf098c50cabd7b918e98ffcde77f81c1b733cc0bbc6e756f3b8f0f9363ce3e52f221acc03c0aa99acf050d549eed3c9377c2c7535dc3f2b915b39d5e23ab57cccb52fec4a2849e357efac2531f325c54a1d60532795a8e2306ed8d986bca52ffe1d4f350d902128b6e61b8eaac42a40a24287e0ef52fb30400110fe48bd622e6f831afe583cea88f8ff1aadb7439767ce7818393b007d8830ec443b678fb2b309f341e7ac9f1b26850787e8bab5f2e8dbe1668d8dcf4f838012b2057566a4f123ab2cebf9c24b58b7d5f171e5f81f1121be27cd6e20e9acc5462669d2b0358b4e860d3ad00b2400513c98520eac1e4ca78e168370cc4024ec0b82621b65cbeb3dd47aec5157ae5a72decc0ec463664a1aab4cea25f75d7640ada6c83636684439241b68b5a892fc41dcfe67420766c213246f81391edf24a181a2516bfb4f6f8081c5243aac9d7125925650d29729c7b33de48f1c3073e49dc1046dcd992ede758196fcc7129034d3e30b6ff5af9f07810e1632b101aa6abe0e506178519ef34f7d024f7f9a47b4115d28c2523feeed92302ec104eb24b773a5b4bf0415563a9a611227204adb8330db7c20867a1f35ab2eb108cdf453fbd6d0c2c6ff41be8a3a7b9c87e57d21eeeceb8f27b531910f83f1febb285d709e101eb009174a63601a026b4a4dfcdc45fe3e97e8e069ed3bb7da3c9a41ca707b39aa4ccd6a7d1b8443680abe700cf4e294135bd3d1dcd7e2475183b2d235323dc5a1fd835aea3193a0fc50b34f6e5f891b6ed10107115b16505a5079f0cfd5bd578f500ede18feefeba97a12407c384a27027e3b59e9d3a4726ff5fbb18d260dea5943dbabc4c83611d0dc60d0586e835d126bcf5f8e310839bf46368e8cc58104ba888f274012c1836a1d85d588069991e6db28fb08446f6c0bd8bd087e04ebbb7ed185a82970c69c179c02f1d036aaa177e7bd7a935ef4997eee0d4687aa924cee54283f53f6f3a0bab1f4488c6288db67283181386ae1dcaf4ab6e4bdb68bd991f101b691b9ce306a05955d26ecd75bfaace6e7df677a8cf43cec0ecf7e2373a639f442d9d04eab895eb774bdca5145df57b56397f893342228faf3b1295fd92cebcc1858b370c437d16cdfe083e639ebd9fea280021ba10bda9274bda1556b51c6cca3a149ace9dcac474eb92f84ab533d250ed9cd807cce444cc1aa367f21b19
  | 9, 8 => 0x3ff203218dfc6c0ee901e418a099f3c43d68f805dae11d2b1e19044c6358cc311e72e4e8a0e73167ffa503359e00c37ddc0ca4855443fdc03d6718c25395cab6abc46fb41e959519e5a17ccb4935cdc43e2eace47bdff9017cf171af67669ac9742ceeb94e022759c0442f2a877f9c5eb074e1f25a47ab1460ad279b22bd079a88abcf832fe06e3a1289e2ec09b6babac77a8ad4fcde92c460dcebda707556dbf8096e0278a141053a156b8e5fd83d0a5457ecf98bef596b1f039c068e6bf85c320b146f93a5178aa19386d8e975238841a243e9fac3c111c8483c4068745f95aabfc069c9e19826d8508b37a025ccd67cf6fdb543164af4d1e40998ad1fe2d9ab5b1dc415b53aaef79ae62092113b4e9503f0b2c93a800c23702776dca297c7c259efec19162ab0de2b42c7eb6a9b267f2f2a48bd773a50afc11ba1c54a03628cf943a70f61727167b45d36f7add8cb606a8c33b6254aa9d4327a002743903b380649f0891558c7d224c151b99e7565b06b875836778bcdbd63b4eb769fdd00cc8359a3458e2fa624703d2f0c904a501762d3ac32510985e96cbbddda0615be2893527182cf6a4c9b4acea9289e2166f3a976293adf8197c858cf16cb8317e4bb531a3118064cbe518ac395f73b8d334a40d9994394a6b8b5814ebcd9bf474ec422235619fc028cce8e4597689a2740dfe32ea9e4c60027d2d97460fab7966cbf8ab6215c765f7b638c9d33c5bd911d81c8b42b5e64d1bef210e59e0a8d271aac6041c46c0ef6f7dfd90d773521ddae204871d3f77d5d70dabe92eae886b8cc1d336d82d372ffbeb2de72ceff13a688c7ba68c879cb8bee8d51dabdd6e338889418fdcfd861043f3cda118a4f38feeb6e2968bec16d827c8ce9d45f10c5b27b8b8c94cf3fa7affc0cf0cbdcdb664247fb557c868d9efff541081ca665d670e2f0f79805dca1fd4bc2c8ac99792e6e31364585a5c2966c09c1d895c5f1b15c7a8fe698c344dd95d6630acaa9850dff51ceaa615e3aebf88f9c335227e6b2cd0e61c0709411df8347293ef9e8f75c3300421862c3fc0f426ce7aa1650b16328f5a33288b1e5936c9acbd2d1c6b2a14cb17ec847fd32078547db07876241e27daeac555195306af138e6d2ee08b652f4dbc19457b7c85a624ac1d77ea5301a1c01a996bfdada4c92de3547eea9a9d76da8d8b01ac78aca041dc93354ade0cdbe447a2b491ee344f4cc22ce4aa823bf4019e3cecc8f6391ea7edab4a9c44da7d1ae77ab92383d6d2cbabe015d90df0caca200aa95f004289db21cb24527425f57ebaa556f2213be5e7a61e0307701fc6fa7b2039a4591a9733bbe6e0c4760fd2b7d6e5e00150019e83e188f789f999ef0a9f1f7b92b41c7ea39ec6bb181d03ea23f15eb9d2a7d6a21229a10012a2d195dbbc0f900baf3986820b743d05132991645
  | 9, 9 => 0x4426f3ecb72e27b48c78b9c611f2d700353530f8d1359062be46820179abc708496fd00cc5a00c2381d916d86b00db05243887845bf5f028f79e714ba159bb8982a7d5aed395baa51dd1b5de5faae74128a34100c69d5005aaa051f006a814ce14a8ec814e7adeb7ffef5686d532a7e52a5c6a7196c3ba0da88efc7455a722dd557c44d2ff79e847288e7a7050718ecf52865d6f4bdd931f2fb3b96d008b76485d8c7d749844554f642ef4e859c50c174afa9a46f62089adea08a4975e9a41458e967ea09aae3f4cb5f1d8674f11a3ba551559f83aa684431400c68d4dc160c3fe833dd1b616cb09b9013c46faf7f6fa3d649346d14cee63e618caba7ebbfc02b9bc31be425d1ad23a711cd90ce90a15656a2b03f7d2ddb56e4565ab6b428a8b481d1af989d7b1ef91404c0a21b5ae9191e8e0131aa12ae04001e2b6dcf0ebb1359ddc248701357a4c3771bffe3f8feeb6e46259331f7a843e2446ee8a6611abf7983c56c1dd5775065b1a6401cb830764615397551cf1d3cd9f70e7e61cdb7be984e63f318f04dc29297faf310565c9c03f274f8db058748b73130d25cd498bdbb712778824c794fdf2da39a18823c8665c1465d3b5f07cea99c16b560a67d2c2dfe0b568d4c5535c4793a1fad0439d7efc18fbdcf8fc213e373fd6cd0cceaa283b4694dda1ddf8b8fccd3a2ec3b12c4ab72a6c88506258f05691ab4176376198e1bca19600ebfda3507881c4dd005504cf5d14e64e5f906f320c10fa320f27e1216513be3ae5f858d3e46b89a1de07a678db34b0935f640107078b8e66618dc23d86bfe68c41bcfa2b2adb2954b7c536851a21aab382d91cca75345883bc1e6d061068668c6b0da36956f2447853e533d4a6755c3105b5fd1b0d09714c555fec7b21a53b5950e00c883a4aaa18265ea1daf0f30bbf1fda7fe1d5cc891f6fd9cb616f4f6f12b63295da75ca71f95a153b7945b7036182c4700b203e107aa0627086eecf653cf4262bb5629d8b974cdfefb34fe257a2ae4ff7298eca641d025cbc29e1038120c35c8b1db1340450156e4a609651ff40e6050db5b9b4c6e620c3b9ab4f6ff72d49347eb595ed6ac371249d0c0e3ee6d94a7e727d422dd2b45fecea7136a784111164fc5c691a5780bf26814deb043a07c475a69cfabbcbebc824bf977e1c2352b95feb016303fda83fd1ac9399ccab3d368e564a93b842f75d94ddc32c84ad342b631b308f3c5ad21d384a1a955d86438d540d8325ebf3c0c73b3c4a3b7072042f4c9a372866a06c2ca65d77223f12bc49f11bc2d36a5dea97a6244f21cbdfeb67ccdd2ccbd81896fd8432183147fc00978f91a5c9ab631cbf19d2f74b89607c3686b60f7fffb153560ff654008f5a08bed13aa7f1feffe7f889a94f22b25ab0e80e17f162ed0dab60b866252370c522f2a1db8bb25492aa0cac
  | 9, 10 => 0xe71ba06a518553fc2f14bcb99dc8415f77e80c19a1ce9148573200bda13c32724d64fa40fb5dec80b222342fe573e53a917ab61e3f3e930ab6ae856ddf745c634d616033bebd5f3d022b9eabf23edcb96efa89a0772f9524e86381191333d89896a5c66bd08550a0b06525d4e081cda74453ce0920a16874851021bd0b97370d6500e2d12902abc3833b38aaf0eb18512a929638edc150ff2cc43c4287d9a9a911b2f4c94d3ba255fa5f97c8834cb715adcd9624a550f8255f1f848e4cda3d0a46e0b57eb5d39075bb3d8d5c2274fd9e155799ea9880a177ced07373033aecc1566fdcfd10f764dc00f5f6573ee43e9b09bdda352ea03d4a2e049961712381e99b47adfbb290fbaf911339c43955a1e2810781923a09e94cde8271ecf7eb91ab3ec5b6bc7fc0e1133696ec69eb13ad063e58d5e55ee8ed4e7209d76f289b7e2af6c6dcbb4e3a4872c70bcc7c6a64428f1240bfa36cb77068aab37880e48d5356128bfec04706f0cdf8a07026e03c11d7b7518efe2f634f233f459e999c4ca32e04cf5f789258f1eef49defe5104eea6a4886395c543cdc0894f1ce4b968876ba15ecece5d39dff041697417099e3089574d0ec0fae4ec60d236071dad3b8252439f076d35fd2cf6b6568f6f108cf11663c8f839ccd98152e3ac320707df2bdbcfa13ce907380b6de92871c318220187228d8fe6dea39655fbf5802c0570c4c21580d2419024fae38a67ae7c2e0031deff46d733b1fd3507c5f6b8e71b85679aabd239228520edbec8f7e8d65d91b58aa8f5ea0bfe667889c9bb2ddd78d2b1905503d99be793d74c9686ee8a72b244d5740138a1be2a7324092cd07cccc578fef01c6ff1f84243db0a55a81f9f36cbf5e14cec5aeaadf3b9c5c1c1cf69fe7bfc575fbcd660a6dc8d1d053db9e76c2faf75306d5af441e3746b6ddbc60083f6e6358ff46e99796258f5ebf1ff2c8d9920ca55f54d826a511ce095414a220dc1fe693ff639db4f05e543f36920c94bd50dcd701baf12242623151a1327cb6880fcc79a7a47b84e1dc29e5c76b54a2f0285ffde5c2252a615d2bbebdff900c9051d77fdc4c6052f9087e2403023ce097c8bae73538cafa81a5a1ebd14eb3d823a632b0caa83726184989363d786273fb2fe9fcbfa31d226c7d12b31ad69429197a2a9cddb12ea4373a50f00f5660c58f88d2e294d22733890cb27b48b7fdd345e684f293699f1400989fc01108422a74bfebd1b61cd55090b4a74698a5713f0ca3a93a59a9f88ef13a7161ede4f1f784e0328cf7f779ea490d5a1105a288a2241ad00a2320d7416ae44a695e36180c1d0aa475855c68154e34ed372d5acc7210e8105aa08ee230cb6c156ba1e0fb7a0767a3ad6ba31a70b96af3881b223b6c347d11aa32c3f9c7dddf0cd2794da3ef96657292a29d321ef6bb3173e8a0befa361150
  | 9, 11 => 0xec054f6cd892f0217840a2473076099c8c92d9fc98f656dc2da019cfd7376ac41a455acb94837682d6ce3fc0c80a3d52ed7b47cb57d5f4cb7889ae3aace0ee15a60481d59663a190817334b2ba46dfe99bc4f5945241db7eef3fa3223452f7a54e935839ba5907d4eef24f2fb0f19760becb87de66af595a6548ae505f753f9f6532d5aab0639bdf54664f30060089eb560b96865506b7d21dd6fa4699f266e8f785a77d3507c0a0cb4d8aa9c60ec79464c4730cfeb138c01a62987584edad220966bcfe9904054d3d8085d196ca011e5c14bb4f8ea06ba9ebba91d94f69693513a2980291d4dffadfea11eb4447953a9180151c90ee534360539172d76b8d5efd53bc5d1909b52b6c2cf4b89072d78e495f71c031fb807cdb0b031e439900a6cca887e7ced2ec3baffbf53b75d8b2f5b446b2e6223b93f50f516da24f83f3ae6a21723eb078274b1f67459303b89a29278c529a4c23b91c7325f32af7aac587cc6d188d02754e70c3629c7c6ac0cad773536e69f86b2dd24bcd9f10434dce18401a50828e93a3600291f57cec877948415847332b7546bad9e920c90d6392f6a946d2e625f6c1f0c88e4848a8c04a122d000ad236cd56f96ca2ca4e28b44cd817ff3b7868420e87522a2a9a5586a3ee9b3fb700101538201622038798d760ffb1d9f7f2a7e04dcdce384a1e619026fe68125dc6760a408102ca73a25b3b6f2f9546ca0aa179632ecdf16fa45a2e2df926d23e9db7fc7432431987d75c85f191d729ad2f2c071b0ee064c2bfc469b4de94cacd988dfc293de0744c79a9b0d55318b1d88ada57f778104061d17d0af34ffc8d6371239bf830854bdb6ca5edc1e9dfd4ba1aa106e396e83072dd9b7fbe05bf3c8b3413c6f7c4be275458c943519a743becd6412435c7af5cdba409fd0c7df6628c2c0c833b974997e12be269baa1118cc1af16efd1cafb300767c4de65f326c837e4b26a37ac960af7b1752fb4f67b7ef4dc3c58f1e00a64d7a24b6c9ec37d05b96a1be17fd6b0d1dc06577c1daa03486a8b3d789999edec514eabc9a3ef773fcb4566a9e27b9fc22d2c56b05a5996b844414c7e9bfbfaf64bb2ec45a6b95af669eac63e4a3854017a136a16a944891d6ffa682fd1db48c9c2cc3b811fdd0e272139aefcc37915c086395ff1164c17b8eaa2fc7514e6c3a2e20a252543636eff3a3abb2e88ef2da0ec2849415804468a36dc64e6d04d38e2bd2e6bed264b9ea8b59fbf307f3291e8197f1fe2dbf62d45dde2c07bf3ad6878aff8a00fee3444eb530fbc0c4dac304a915d84f04a586d0db066a6719e3e71fa17bf8236749fa33b4c3f31d78b12edbcbb22fa1d7ac786f6e17e6d47e3022ce1dc0e0ae8d1e836e560862abc3a0e17596dbfb9479e2003fa3cb066c1baeba22568c790a4fb6918fb5a7315f307784bde6faae16fb9d
  | 9, 12 => 0x110a4408253abcba2f177ee77442a440520d8cb8133891fae38430747e0430c9b256b1f8ff5009c3c415f267b8b62a9615819e85946fd9a98aca146dd96e3e2a2bcac31196cdaf800f492f0b077cd63b31cfc0dc215f1ec0854cae74164736227e54516a252110694c120ae97d56507b174d48be7530a694f5ed3a325d281693292750ac7c8a719b38ed52a0977638d0280bd7db7d9d3872335f9897f3fc3a177bdc08899f70d09fc23c95a30baee60c0a1050e036ee596467ebbe0c4c30b657edf2e85b1165e548266d93831c197e8d27f62776facaab490d06dd4497cb245f6bbba69754cd4eabf9aa664057071c42505bd237d077360525bdfdd447d83f063db0518e04340274995832ccda53df6a64019780e8bf97514328c9ac1910bd19a50be706987bd50b12e5b3644ec6334fd368a49a53510d45f8a9156f0604e35677948374818bf7a607458c14ba3b59399b791e4d1e9dd7dcb3183d5c592b6070bc64de642feb11dd36d31c06131b81e35fe4f38f1af54f647ed92934791798a629fba4f90bc46c93860ad5b16f2207209939b60069d5cbfaea0a9fe2784ce2e453001da21b7e3a01cec86a32bff3044a5e76de366bcaa022921f3c82473842eca937bfd0a230bce74570536fda1ad5af88bb5b0c5b471af7f66291cd4f48ce363f559b08954bb065edc6b9f67f2684f1e8b0c77eb9605cd06b5f0e5f79decdf74c76dde38df0b0bb4c4a49ca3c53aedf3ef876afe13e57efb58b787f44409b4eefc7fa2ae70ae9ffcd4e5421de03c270af0f16589a4a3fc8a732ef739f651068e552bb7b4979577a7f3491a0eb30f06f366ec2289437c35ee7b9b467f8938f6b16b9df8efdff474a9fdfa0376932f92a19acaeed4a52c90ec02c8707c25441928c5e3909c4ac6c46a6f9751390351da4c71c4d858c56f774b32e4a82c425d75c5b142128e6cdf94cb48ad563b1dc1d2b64b8e57aa74f5d70a3d606fa66b60201350f30021f98ac8553b0677fd48f47aa342527fa46fd44e16ae84546daa26931518af4a1086c1476ba361bfcfb30c801fe7e8dca277552d88c7bd4f021e4bfa735faaa06ea25b39848263954968a56ae2b378c6b2f48701fa59763205ad85e9d0c5fbe3e67919eaaee6cb35ead77027985d4077863be5542b189e3ab792c2ec75e12afbedafa1899b92bd9991932cf0c1ae974ced10f221fa6a5c2fa992e895e6c7cc21b20ec70cda79ce6e88ac417bf5a70b21c7d449e7236b0e0b80bf30897fb6421261b65025c9e45086bab586202aa9ac6fbfa37ff985b162a2df4035e59f5be3a541429bc6f3c726c75f9943d29ea2d25b3c4a95f5560f22047082cf52fa0532f98b4a4e64f047fa6f3f4e574e4100bfe13c72191e4106ca8e3ea48e29da6475c2c06e6f0a1a1dd41a0aad1427b827ade51b027d3c4989626bc1728bfac
  | 9, 13 => 0xf2d4e6af628cee603ff16fc1b5d81c13504584b269a5d334fe08be1b3fd522d6df2076308eef0923244f4a0001e46dcf4647134d3e121b82d34ee46fe3741bdfc3ffd7837ed74c2e2ef7a75bc43b655a0990c22ca28463557b913f68ba9c1902decd1708e8375d60471d1130c4843ce72ab482157315d3daeef49158ec87d19115b53313314c37c77785f501ad8ac15b2f20e94e7de02d8ff252f9c2aa8d5c9b8de74f953bd6f491464b0a61d9ac9f9c535973d9b50a9f3cffff074b69b3ea02271c554d24311a60dadad328465980f313449d0a8b25a2e37a09fa688a1dc56a3d87666a5c97066945afe06c517bcc7d1a6f52faee01419c1983ecaf16286dbd1cf8f7e547b315af8150aeff48fa3ee8132769f13f5e0e78ead497ef93f351ad321ad2309242e866512decfb5c84ef585873d6f83df33dbb28cd2a520c078e5e574890e36dca9de14d392890039d405358ec031a8fbbb13444ca141b77bfad17d5cfcc98e6d7379f93beb007cc132aa01b5a671fa64f78e2926f1b3e53eb2c6c18b047a16b6ed370af471fbd595e0ad13363cacad728b8b38d326e4b93335ab7b526f22b4c78d80bc2334fae1af3a4b4d64a0d7cfc5b6a33f6ef267312c6aeacd358be786b82bf6906dfcae883336d159f1651bebfa2ed475c4f048d47c3f32c279a45c0e5866a1806431a22a7f461a818f152f802fbb41992e59889fa9a18f76ed91aed23299e7de5f53e01c5b93247369366d5fc71a317eaf874ca35dd12a73c26185cf0e1c8e4e111879676ce73ac646da06bf9d938d1980f65365e1ae14ddccf801cb1f104fdf81edf17dd9b802f59c28f1d37935f1b85fcb8fa910fe5705bf1d17eecc434f20139c89030a572c50b804c75432a5ea3fee8b6f9752c831dbfd21dfe36eec8846b484c7ac7a7b2618c888864bfa1a39d00e8fe1d00cf55ea09e236104cadc643add4f5d2d9cd71426341c9c9b1d0c2464d24412a2805a87f92aca205d6a179f9aa98ad0e8775184478f5f318f45a1f9eaf1735be9a4e7e3770c1f3de3a5148a2ce0d3d57310ffcbe2f8d7250be8d36bc3da44659403e76b8bb0e7a5b7d7b0ec468de6a61d3572dbdd5a807ccbef70230f666676879c9c64f5435b33a08285efd8e5bd054cec0d620a00735fde95455100bc51b8ff3c2ee7ffca89b9f57a723c618f2427b7366d967b86b6451637990cd9e9f99f7f1cfc7a61b692dac52f6082107bcfeaa6b1cacf86c5fa1cbbd2d8a16191ae6e2a6eecfbf4881d8060cb1881d93833c27618b89e66296a6644fd096879eab94f97d25dad371539439ab504bf247f9aece2e4d4ccf5ad2fcdac8b2608e0a301ff36b9314d1e5a3390d6bfa0ad3e7e761e20d59f625070604c73c8495343390e5af3bdf9c3be6ebae0361469c337cbf1dfe0ba45d99f8acf571646d256b27802ad496c4efa0
  | 9, 14 => 0x9bb38cdecc0774107a65ab859619ec8c0ceabb59ae15bc435a612e7753862e4fdae0a66ff11ddd94fa4d8942e142161652d3584fbb490d5db26c06da75ddb10e73d3417f42cbc71d07e9671ab6f9d521db9a9e866a7444fb17842c10b9e95d586f5d6960951b42180caf25d265fd2e107299fbecedae2e71610d05a926f93a4f12f5a7cc14ed4eedf77a85f9f8883b9c8663027a700e58ba7958ce1a44440d95a01310b129f6f286d8dc3392ac91f3e83dabc77b1d3bd78e4da61b8c565b3ef0ccef9cbf7afffafff3483b59b2b2daf0ba0648cbeda5b6b4fed3d2228ef189a7447d0e3db11a7217ef9ef4140c5db9e914e80962164b6783e952e677857c4b98a95ebf63d20119be9e29bd3e34898c3c3ff89f59ac9eca507dd6d918b23bf52a0a543fc7dd2bba3ee7890909794e20b5fefee106f27f37dfaabc8af2bd56d089b554cbfa89954c1b3ab2b0e05ff2956e1e5840dcd30833184c35940f399167e74ac20679c18b834641ed81a3cc16187b8ecb7922800afa5bb00ef8bdd5f16440448fdb980431064536e473ea8bac0cde3a477406444a2b43a47dff80d5c60ee42bd42214b8668b313f80cc3b5122b8b5cda3081f8d822c8ba8fcc1f1736cc8fe108cab7a6409827edc6885ed002aabb7d4f30c39348162cac7f0b38500454e0b6d875ca987ea2990aef29902db1619d3c8a49fda2cab646c376fc6b3b56774caf16f99fa2004240bb9aa89578f4f79ee3695ed6db829414f119ef19dcc63e939655dd12b9a7d2738378f458c7662b93c0bf870006d68806e241213aeb133f295e61da8a05de2f3a63b407c98dfbd7a95e1fc1423994034bf2b922a841d1a7421bdef1b7e640b6184e86c03f8ae8d96099229ad03ea122ebde83f50d74555d3ff769a6b0401e0b1e43c3667f999713f975f605afc0a4b53fbb651e7b5cdca8bd0d1547149a3051165a80a9e58253c7360e864fc1e44d5bc733a101f0833925cac38c61ca505d2f6604607606b71d8a113f57124456577d961ebdb2b7ae8b5df5ddaa04fd569f4018c3958c7e6bc61743c4bf2cbe78c781079780e831cf3b86ff2ed63422019c5854120561ed7175db05a8979e215caac712b57c4b9368a60dd083f7d480a506af43fda61c7940c486bd9229df898adb479400b77a38ecd34669107eef9f255b04562bb3a92f931b48da34ffdff5cd45133ea81a77fc7fa789a20b3782fc4c02cf294ebd8d53c9bbbc94491869376440b8fed1cbf336643be865d02da4af62668ef029183131296b4f575036cae685ecd3ca2cdf63c4ff3d9668930ef71a2f4ff552af03fa5fcc4884f0034c471b356f9a6e86f488395a8a4f3594f408eac04364295ba8dd8a212b51881aa0f907da46f21058ff2f81e6fcc5feaebd84f51518b8776e91e18b66e70fa004ccbeff81a3458e87f179496091ccd7c
  | 9, 15 => 0x3e07c0f8200420881102204a094128260500a0148290560ac170300620c4188310660cc1a8350700e81d03c07c0fc220460941342b8580b01642d05c0ba1782f05f0c0180308640cc19c3486c0da1bc388730e81d43c07a0fc1fc4008611623c4809412c2584d09f14a2945a0c019032c6c0da1b9d2568f373d51271733a5abb923205ca8b9a0003fa79e854c57734fa7929d5a36ece8a34e9dccf5f056b562f5dbb7335fb792be1c15ad5dc172b5ba57b25bbb872d8b97b1d6a7668ddaf52ccdc362a58ab66d5ab3828dbc156e50df76c53b336ad0b35addca15ece1bb4f4ceb15b05dbb4a8d8b17ac5fa97aa65a77b5d7bd5ea5ebb730d3bddf0dca35eb5ec366ed9af5efe4a73ebe1b15705bab72adfab67250b3566e6b772fd99d56fe9653ca391841769d6a1cb2dc53984891ad2b8d745c688522f6f08195cb44ed0547fd5787aef8437c3f165ce8cf8b4ba3ffa7b78c5524fc87081f74d33c7a2ac07c2f70d85e3308ff2b1fd2c90651a8ff833f1b25a18cfa766d82652ae4fc2c45c2fbfcf511c9a0b33e7485981b5ac4e8db2c158819c295c170f90aac542b60a22993e7761743c6914fe8e8a762b9bb033e5c1c10c4b010d2e173fa2abc5e59546f2a2788b62513319ecd43d081cf739441a6eda596784ca99bacc89e35c109b1a8d2880dc0ac15a584f0e48ff856f613745857d8e217b37257549245a6a92135e976add16dfa394a46e048c53f89aec0d521598d48756b4748dd48b1a11137805838c2bdaeb91f0a98d4cd67cc610fd5618a602476499679271d716db6fcc5c8b1d9110c835430fa4f4199e2446209534f3f44f9b031a57bda5a4e09d7d135759bb6af296116d90b40fd6a06ab49b2b2bfdb91ac45ac005e21c4a496df6a8b6cc34c5321cb17acc66ab61e9163812f7fbf565bd99466024355e7dfc1f6640f19ee6bd4799e986eb8507d3b510fb6fb852f6465494dc30972077ad9ca6259d1dc51798943f366414e6bd0dd8353ac4b45a4225131282d81cd3705e629c1e1d41b6c1c5eecb0ac08c062cb0ee365600010feb07e390b6cdd7fc2dd2abbc211fb4ba18388b21fa9f22d4a7694e8f6cd2309a4cf2db08fe71bff9d9253123ce026ae0a2105adf8d7e9670e4b90329a8170ecd84441fc09367358246e741447ad1aeca00347146a2ea439dc866f131c1bdb7884c57aab7cb660cfc0d5810a043272809ab0a42e42d661032d136fa48e1f2c4c4663be1efd07a157660dac73d4812e43e59654a94706540b88e3422e2bd1d08c45397156b482d2ae4feca3befe93ba36709fcd540b2ae0d0e2a33965090543dc658878cb706a36aab781ef180cd86b0e3f4afa873214cff82600199b17abb358270eec5b7fd7691a3b7942b39cd8c80b5aea9ffb163a33bd4b681580536cc7a14da83232151942c0ed1302dcdf4805d7155
  | 9, 16 => 0x160aa092076032019fc5f71f35e95e25e09d6dce5cc5cadc09ba5bb9b8db55a8da8c8ec12e14a071fedff9fadf89f09ef1ea5e75e4de0dd55c99c4dc59c39c0db006705b0248254166156015f49f59f05ef9e25e25d65d59cb5c39aadaa87304a423a05a009fe1fb9c75c5dc1db4dae46a845413a145ed9e65e55c1dbf9bc5bd9b75aa86a064c17806002607204df2de59c8dc9dc75bfdb19a9a089e95c75b7db20766019f95ea9d5daf5af5f71f09ec9ea9e3dbb5b8a009f89e71e09e1db7da948e07b1fa5f39e19d6db75b11ed1e7dc5db9daddaac069fb812c0b5fe5ffdcd5cd80d9d4dccdbadb99ae84c602dc607f40b4069fd9f51f91fddbcdfddcb5ba00580b0085eb9ee075dce05e05cdf75cb9cd9bb5fcdfb5f99ed5bc5f844d8005fcdca400dbc40c85486d5fb06c5fb01619e01b04d01480801e03603d05401046c03288e81600ec1082308e0821f808616418e454c0e03f00a03801440880f01081411402b01202e03b00f80e41681041100604408102208581406a02d81013c10c05204c08e18280602441441240f41000601214081248e04201700140ec1407240680080c80a05a00840a10b41410700c14800a0000dc04a00c06c0220541220ba09a004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040100200400801002004008010020040080100200400801002004008010020040080100300600c0180300600c0180300600c0180300600c0180300600c02004008010020040080100200400801002004008010020040080100200400a0140280500a0140280600c0180300600c0180380700e01c03808012024048090140280500a0140280580b0160300600c01a0340680e01c03c0801002004008010022044088120240480981302604c098140280540a81502e0600c81a03a0740f01f0
  | 8, 0 => 0x3d9f68431a16fd4f6ea8e55b653870e85819269dfe644753c1feba0b3a65ce4b57e52c2eb06150ae1035aa4f2073d236d1adf84868d3612cc132ed51270270e83c1fdd0d3a16e0455e5a4be21b2d8577a8c5a66157b31f046affe4fc7b5d1ab4767672acd4d26f33c275bdbb216392d6f91cadd72eb3c4d5f34179946b0579125d853d25b7a720bd96dcdc5d387444deafd1ec23f0811e6800dbdd7e523498a16aa4c33eb1c3124543ec65d20f7b900ce0611a96b3dafccf7e5c780cb716260473a2a873294ceec6d95ff84e2fa4520611827a600867f79a3773d32b15a2454807603774374fec93c8bd0858862f0e34d3c70a93c74e415b862c0a8d3d4881e0a181ed5fb0a1f9fda63b014aa7bafbcff4943839ae72ef71c4caf907e25c68bb655e80fc774eb50ca76caf2104ca5448ea5fbd23324a655bb9f14a5e3fbc9cd3b5ff181d3c9142128da66881ce196aae2d496f28c9cc269a1706c7d9faad4075833df4a60d6ffba2de48a0c0f6332b5366880d321fdd2b67f39c9aa7bbb4bdce4b7611c497fb8a1d4505021d81f9bbf1e66cdd4db1d24a4366dab38e444d058cd056e8cecb1ca11013b71737f12c72d02897bd44d4b5b2ff77618de6cad544490399a19fc88c6adc645f641c7b5241c9635a4c465c3efbb1d313eb407a35b26899fe1c652a06d145b68c0f92de176e7db3a804c514475b80098fc1b1b1d2ae3852afd52d48e5f4344cb7f40851816eaa38f9e4fdf02700b819840bcbecea39ce4f35cf7d06ef5653223a3beb4c815889e5c37a959210d63364ec7e67407711d1e0d65044733fa5b1b716a5bdb280b0551fa95888fddc74e11d6079b10fabcf76c698a062f46120e849fc9688b020102931ecacc71c3796de702c9f5c576bad6e015a250857f32dbbd8afa113d10a24cfb27edcd18d447acd506d1f128df61ea7d943b168b656a0a90abc1bf236062f1cec683a350cded273daef86c3f0762c55c34005f723ae2ce0762af291481c21b0bf99ce118a2e8cbb38e045eae09b3fde54e9648fd8630e2da99bc9c7d674056dcdd629d9c55f8c0d3b3b6279f93d03b520248ff602262633f00f3b476168ff2ffddca15235fdf9d94cca8d3899b47824c9ce0162fdbb6761880f7f7410f07170c0568705564bd571cce69a404d584ad9040d50d86f9487f43a59a5f90eae92704b2c66486320e6a3919881f2e4da1f33b95b966dfbd5739e9201bd1ed224785423c21d6ab97873615dd9b48561264c2e4eaddf0b883fe868a02845b77a640996b8b001c9cac814e4d214cacb329ab00a87acfbb6a3bd18e8d1971aa1015f8b7721ed0a45288b26019c780444e78bcf2251d905c8b12ee6bca5dfb823e5ad2d83da014ffabad31927756c60716c65854f1172568d05dbf9a088b23b88cfc05c0a1fd8e559d2fa23365fdfac49cf5dae18
  | 8, 1 => 0x8ece23a3b5517fcac444c9084738810fa7909c453b338ed97a43167b5a1bf2add99240cac77e799f689ae3c453bad07d507bfc3c22ca45850aae5742a07ecd557c5efd87f597cd5c8b0cab8a6fe61c396ea16a63124c43d2a66dea2241dc84442c93a3b119885b10ab9ef9bfcf2c5dc5fa152c660fedf26ee5e02457382ffcab9cd481829368c716fb4122fb0c65d64e535a03a5770ade58cc03501d9c485989869d4d35598f23faa2fac6e082a02d80a5cd18edacf99fde49b7d9a45ddad64f1a90b9ee110543b074b7953852b58e6e1241a384b1a377786d5a7e9e33876fbc4df11eab75b1207dea9829c9db5c1c852ac9d1deccd048994fbc678663dc57ca3adee3dd48cc7e040124ca329782f09b2497a46a23baf51ad5e73c192820526591378c92267fefe2bf1c768f2076cb241878813cdbee8491dd0c6b5b2f93d12d93ac3f1d55cbdad0eddd1f829e8b46784d1f3a2bba99fbe77ea102718df988162d4dfa041bc3db891e1a449e12ab718b8eda42a7bfd0d1205172c033dece8ff88110803f84ba6b717b519972f0e757b42eccaa3d034652f1b67f6f6e6df32336aeb1a772be887f4d02111fcde2e4167002425f91f8e846753321c1f40f89b0a2b5aa2c2c3c14dd0d4c07bf7f199baa85fe34e7b2dd9a4670b90bb2788ba085b2441607c0f726cc7d8b3792bac4690a1f06cb49b0d8b4b4a919e11721f6e085b9ecb701c4e567687bec7cf9584e1f2a711f961025c4511d6b10fa5d0957cea25ba5f9a4f63713d4a4ab699740ffe8f3091c98f984752c9f7221ab5693be0cf9e1dd09998af669a4f796e90c5e708a6a8be50b33b4e13811650bc987307c07aa88e39bcbe3d175763f32e636735d63f2f9340bafda78ccf5a06f0decfca5d3f9702aa38b16620a0a82e2b8fd4511307bf9758f1d41aa87ca24063e13ec058452a34aafefa8e1edaa849775d740f2167a79ebab3f687641622ce2b15aba64d7d8e1d0e859715cdddcd8f0b030af92a3180c2b485aea6d905b0b735ca9dc3efa4aead870e7da7f36d962ca03335effcffd4638c125d2602dec482f30d298e8b18a4553bde687edf0acd90f90ccaf4709eba7bec821de26f4364881b05fdee1d16706a27b883a82cd66e5c8041398bdcd35b16d388048dc128d15735b243710a482083506e11dd3d015d1254c7c8d7cd7e8e2949544859dcc7893a5f8723e88ff9d177eaff7c34bec8f30e721c6b7ef9fe145e5e8084f6d2f2663c0b08072bd170477cbe196067eb07e3082f2cef379e78ce2afc154912e8645d4f0babf8c83212f1af224e45a4c36c58eaadb786ed1c6cb4a767affb2a8d4c9068b7050c685bdfd6b76f6aa0a407b2fbfe6f00f5f2dffbf05380543d660e30762cd7127b5587a266ca0057d9ddae50f636373750d42511fbb6136622cf09e2c08d5e8b98048557842
  | 8, 2 => 0x57ac3f179d337882e7ba6fe4a683fd4dbeba5db74d5a40a12640dd7bac5ba44cab9a2d19a29a9f9fceebb609af2434340b682d241d9e78b261a170ca82d400df283c09ab4bf0cb81e808e9b3b54a73385757f50dfc944378ef87f0dfeef202cdd72ce7c9ba009dcca54eb225ef9bad4ec1c2b312025b763bb081eb2745b4fee880a3f1f9ebcdadb83c396df7a3bb0602bd3dea3a2548b0f1479e08418c7bba17c07faa55e9bf7a28ce570609ca865cf8564772d91f27b58de16f89d79eb49eee2991580c6e934b1561c449d9979910884560ec0a28b64a0721728d415df42f901d96e0b7528301778a54f82a21d1cdfddb0e6e62faff510066aaf3d628636abce9d0e34e1eebe6d492750026dfb43343194dd57796290a3fd06dbb35d722ad432405d946ff86dff059fe7f27f0daed989f626359f8c637070a152aea1aa15097b1c35f27c32eaac212ec577e55e14fbf8b48f400b52a69d5867d02196067be099d9528936f03e25799afc3c4aaf12a2b55a497443b3194598b3944f513065066ce0c85a0bd0de33154681c639c80d6e011956add643ba66b7210a2e1d7771c52e991fca3f3b1b2229614164d03cfeb81b2717a3610ff6df93429fc55a9881c68c231edbfad17a5989c5876ef60471e22f7df618845f157becf9da5f47ce8a9f12fea45ca559be3f74c644923a2cd48e7c4c2fb9bf7455f5e56082c2aa8c10d2262e2f12324cfb2e06bb46998c8af018ffe998b27562128515cec3a30d7287e64c972a69baefa1f3acd5b34f275745df0b7801d182ff452e1db7ed63ac616cf1837894e2af7420f0848d5c090a0a758c82a9c5ddb053f88543c373effc3ced1f34732f3fc03e2ec5a436a2927c08cac0307247a2d03ffd94f10324ecb7fe72c88499a3271105e5157c2656808b084290c70e2e58efe7457672236884be0dd87b9735432f8113b01ba30bd06e119fdd1c966e8e54136888dc1fd317491103d611b60d1b4093d0f573746dc5421cbce1a1eb9c1be55691fa11b023dee7c0777f04268420469b8eda8c99f255b33cba0d6ce09720a657541b7c504f83296bb01232f016f7a49d043fd593788763cf9fa34547086357d78d9c8adaaf1a771e54849dcc2498149e21e648ce71a237d9f8e50a012b105499862e6c5aef35a41dfe3cfe722c1788f864fce1544cefbba8e02735817be23ec7d328b424f1fadf4c211fddf486fcbc059bd8512a8ae513364f220c7c4d733874fbc9eaeb30712899bc8f1c798790010731537d003448692268de29e066c98470141cc39042c3251a75333fe7705a15238ae0f2cfc36f98c7f537f074d6db04219791678f083889ad6a2e4f136a5a8cb6a6ce9aa5c775acb1e0473a6419b84e36c073134d3cb382462f7776b1207bad6f696a093ffca8c06efde18c496748d084b37d86e497680ef4a8be8e5
  | 8, 3 => 0x3e94d4b50d2c0999d6d7739cc1984c30dd2237bcc7a18dcd14a282b6bad064b73a416b7bb083b73948f0f235410f6ac6f6695570a7955671a72b4c9935428a69951b8f042b9a20706fff2447581ae28ce51d0d2046e74b4309d1371deb5c3eb735718b2d74db6d160fbae788f83b24d65206ab1936b229daa6519dcabb4543640561c4589b0d79bc400d1f7285b04029aa3a4fff9f7ace5016a0ab2dbeba5c08a62fe05450dcfd3e38ef7309ddf4c2db908a6d4ba901f78cd3f6a7a43fece52f407ffce7ccb091ebd713932f1b3dd4a907b6fa980e6674b0f9425e2ab93fff36dd180367b2f9c87d775034ceb0d9be47f3dcf05595b374e6ff866780c8b067328f14bcecadc680f9070366e42a566ed302670cf7cb3d9fba34806139b2ed843eacf518ae2d55f1b4630935e4df7a35d0a072f6491999fdce3017dbf78b4bb1ed687e22a3b0f8a1573c3c173144cdbbd8669a891fa28eef1d39a5c2f98dc75ca42477083fd4642d39c4f55ac0a14a6a39cb97254a5f50ed2e2ca1459b9f87970c0122fd5ff351dd9b4933eb6b46f5b18c6c42fd9edca66b1270e3f331732ef07e0fbb758aabd47513b2f5f8dcc470f9446c554da520e203a3700a96c33185637c38ea0c1ff9efa6d6f6f5d108a7d5be6e36658da269b453e940e730884b996d7f0d43af8bc033b0bc092f40899b680489dc9d812597cea8fc5891195badb1232f648550131b63135cb49e4694f1f85451c5eeacb1f24bd34e4445531104430f4e80ec2b653f0d9dc462a2bb60dcf81533b4661096b9b672421549e04c821baaf270924fbbf9bd79f69652d8d09dddd7f497951683400c46db09d3dde7df9158dc9360d3e46ee6825eaf414c0a29b8af06187a44f62ca824336ce902a00b6b8fe3ef1df53eaf8a5aad9825b1fb5f6e047bdadeda618b8eaeea8c2857f34ad43db9f5ccbe784ef10bf595f4ffac4fe6ccaafae8ff7b7fe2a85eb4086677836b2d70a7411c5c3ba186621d459066c077fb5d46a560cfe2565db4eb6c435ec6ebe179b0a4ac3368a6928618bbf29b4ed78ac617a67fdaa881326e1a9dc52fa7a24b68735b7bcf869b3094f89f9169be5643d6e62e73d53c2321910e775f7ac6360cf89d6043e9180a1d61c60f9f4f582c2b510d5eaac67e8d4e7104216184fcdff343d1d4124f80807461a9848b8b0764ea81c1ca4eefaeccbca6b42e067c2cc2450873c9f7017d61a6541ffb98255fb133a3580a643cab85a1a971d6d72191e69c70cd4c03f2f4279c0a653733c28b6e4a1ec427cebb77e271a01c29669770c84f7379b7e9b0fb225fa736ad78af12d4c6d058bf020d4baeb09b01bd2acc125af668d1a720b60ae9f45eb161fa953c69a8184b918cf1dc0beac434133cc4bcf0f01aaf4b5f33ff40d0e4842101a1dedb04a481b1ef0840fbadce0e0a44a1a111a353
  | 8, 4 => 0x617ef3151d5986853760872aa163cf15db0dc5c4e94a117f5a2560b6da1034623239ea23f3bd4050ed9d5917831d632b3f13387b02655192a88d9c5bd2d60c341cf1e49ec5e6a27717fb83c97436a1d377a241707436ccb9acaa0633750c2569ed7a48adf5420997a4f081aecbe960fb23cbdc0a6c7e16e9d691fc2e3d0ece878b85273ef20265cf8d10efa6c575a73793f8c9aa3eb094a4dcc725a81c55a4721b85f49e1a00cfdb046ec0bfbe3c95a9455a3f526c86cac0b47073aa0e715ef9daa856f2e8e1a8846d0d6b97303dab86e8331405de984b61e28189ac67cfbb8787da524f2c5488aa5caeb72e306d68700c3e90aca4125dec1411e683d92d64d65def87e902389db871ec8405ff417fad5199440fe323287c3802e8a950a9ee7ec1661d54fbf7d46ce47e9677f801d022c54f8ce222a0f0419b9a1509014271249cbba40825ed322d7d3d8f2379e77727926e1fb8b308053cb5f34945160a4ba0328eb3e8f45bf9ce5611ba030a11be3a090e9c2874e03296caa7c713116727a6e94df1011dd0e2e4308387300be3394c4a3ba25650fa943aeb1b19b6795cf7b37ef96803030eb7698cf30d4f21ba86ceb39fac72f00c47bb7829e1e4c0e6850a025847ccef6c128cb228b7a66ee8077576fe4a0bb9b902b807c0bd0c6af6dc1bc409cdab2deb613b436d378a34c700949711c1c48b2e3c0c8ef100cf5ef152c40cdc35d88b4c6d0d0e21814f6660599fec26f0faf5d6c3bbc567dcf3de0ef6419e23409a97576f9628565a7dc594c113398f4d90fa49e5ae47191186d83b90268fdf6b0533c34aba5e1d480d645d3862e34737491370ab145a6ca9f11832eff538b49dae73c9626a2149259faa6a112fc703c6f465c838cec79fd3022c2a43222bcc733feb4ae3472c1058ac7a7d2500435d3793bd073fdbf4ee57dc359a8dfcfffba59f77809090de09b0ea8dc4350e36e81de96d9f75c71808ca7f540e258014a742f10863fdd59a1eaa28fe0b04a853bfc3af7ba8ba9b46dc20caa86671e4feff92ecd125be532e53242159fb413505662b2726cd3f4889a1fae6b809402ca6acf5328af096f75f398107a3a8164cd85665d464bf92f9c98b66baf4d3403bf59baae4401b4efd8c8a7e577d978ced6d4cdedcd3cc889b490649b2b8ad6e319b37c69c9a0b8163b7e8af00561b5d9f436c2aad5630534508716b52adf01dec0f68b2cda77bbd7370df03cb74da3a466bfc5ac256f773a8f52dea3b1dd217f24025270b969456412f825b1fc6a2a38009cef4e52c9171ca77dcbf5e951d7b593ac082e1c04f36222ba5494034188627b02477b837e78fb02279545003f703287cbe5312135fea3ebda7ba906d85783cb24eb44d9548a02676a9ed93a1d4ee2c183f10830e70e517ab526aa59b454dab81fad35a2427ec7499e1fc959e18957f
  | 8, 5 => 0x37250dcb723b3a43b547d9a373c4ff2d2e5385037e3491233a5ce9df2899d93516109755eed8128f0da58a93fd121e1b4f51d047a7a7fc7fb098f8fad9ab3ba4c8f69076b39a8c3ee3eca11c21e41b84b56190b73983a61951fbb1b795ecf67fe8a5681fbabf056e7bb76e991ec98f41e1b2b05b94d2f78c44e7ea557b550d2d66fc17d7ca88b1e431704bb098e930dae0b52ebdc4552dacb8dc67c4bfea23693724bbe34068c32c8a54e9499d3405ca1fe6dae205320cde410bd82d712644b8d7635dbd7ab81f7555bd469ee189b517483867c8e6cc3669785e2367198a67b56be25cd46ab1e257238f50da08b62ea35514521aedf6503eb53bb2f64335ac24888ee636526377a3e6104ef59c0440f91d525ba8dc0d22eda66118221b0425dcec78bb9764c4c9f736ab4ca99b19875bb6d3f3dd8a8a2063bf75978fb78314cebc71a442c329de1da9ef32b4860186a1778130086ef18b891309d2c7026f8d9f88cc7e715099720a273916de069ef34f1fa49a2196ff35affa7263e64af8c202e5ba0b450fb063bcbe999b44f1532678705d9ed175146f224ab5a6eaed2551058daa027b0eda41347493b95da4d38d6357aedbd407e94127d89d3e731bc495b0813f999686c7d73564fbc40a38734d091df518744eb2600a94dbcf4295444c2813227841c7cb0794b0a4a7e2a81b380d78f4655c5e85c650ebe86d8837bc2d82b7d864a30a58339d5105d23eedcbd079db6aba604a7787436e3ffd622c6803f2faa014ad1b322b1dfa5fad74eeeaddedf74c68a94f6fa77ea6ebfa20be7d75c0ee9d8c610c46be0f6b53c89ca444b771b4c9d027d39e6803d2eb5730c9788ad8acca866ef7573bf03a379caaa58bb6c57bf407179434edf236744c72b8454456227aa5d75588b41a39fbf007dbbcd1851066371279f129431f731a9d7de4514d6556d3f35f2268db7d021749ec05244616f064ab7133b3eaa64b20c649999c32579030bb95c587eb5be3fa7769afcd7f0e95a5d4c5f4b1a4987d739a4d07998050498e0fd3ce08eed587d54e0a6ba8042fafaf483ebfbb23e5da53d4dc361dd32b975794bb558f8d752a0fc3513de1e497a2d13a8fd192bfcc5805f62e3afbadd811c26ca9984e4fbbff0d70a38365a0fc07e4f145fa83e41863f8e4f335b74689c14c599f5bb9b0679e1d2bb9cd4210098acea5c0870c9931005ccf304a57c77b858aa4b1575b9a42cf8cfdb0d25994bd3f4d891b6f261167ba893d24a26fecde773f369061967ff6b0ccf1f0799e3e6e2cfeeb179377b3c7eb8513227c558422d4955e2f3a214994b99b596186e18e0abff184b9e0421b3096e16f3dabf7a53a626ddf58331cdeffc9856a2018996051e09a2713dccab2e04c0538df2d936d7adcd40c2faac438e6450564b0210afa7e4d11b59aac114d1c88e993fdf2198c
  | 8, 6 => 0xee8ba6d2ee6bed21a7e483d6f15e6b8ef6be102640c3156d1e7fb18d60da2844c9040a6efdee1e7cbc475202fb58ebf6a3ac5e36a456f0b89e269384e3df841d63ce88e765353ddf495c37632792c8488ca4075bfafa8efb1d04a6f284c6ef3ce50a5f530199e063a3630ea21b90b24c6fa8249701e6f2ea6466ebb48744a1a6fdec9edf618184d52f27d3e68a6f7b63848add4e5c1c399f3ed17e07daca87bde89523bc085ca001b3a2d25c6fa0c10ad74bdefe10049f5592d12a3090cbc719138d95d97c8c07083ad0ab63b9d6557874eb419c978fe596cdfbe7757c3a1d99a8d7fdec769cc1367a06a4f3d80bd3184b6847718bb38348111425eba16ed49e62844d3e185004a3d515d4adbfac612bf0ac7a1fa6daf4646574a774eb01351746a3c4c0c1ae0f2ea45c0cbb64a1dc00e2885fad3945fd68a5c273ca4c13500e8f4406abb9c22dac9c684c41998e5db4fa5b30d6a3bbc4cd5803f0fcc8017dd42464eae9ee7f14efc0b43a7ab5508d67d8d4186e48851c36e516b2fd898831ad3c82245051983c161b7fd21d9f3d986e7faa3746c5b1a661c754ab06a275c7dc3bea0132f7ce71dafd449dcc1d812bfc4d1167e509e1c00f20afe3e63a8050374e855b6111320bcd7fcaef4fde0ed8395a5ec92eb0f2020cfd1ee476e1db23df3629bc11774c7403b466a7f55e07fb633a78812c04bad3fa2eb0b04b0f411ff8abf76213ebe00d1894702774a29d6621cdc9745348e93a726505bdc966d0e676b6ccc0cf8f79f7dd84e8ac23c2c447891584d7b64c54813cb871ee018647e45f46c6c3d5e9c14162ef96d6f38a467774b26f6b8b8438de00e83ecefa422a8314d785ecfa7b47314090a89b446affffd7e2bc7d2a0be17bc8ce493858279c76cb9c03c7da97a381074575daac587284174b312e5b37ada2e0811163d16868d4fd01e9d11e288930cd533d7716fec1bc7821ddcef49a1c703e7e62f48bed13e8714cbbbeb6509b295874e627f7a4d7356e0bdf2b58e0895fa83d860be79df70aec19fd5f8c7f1dfeacbec6e24e7962b5652ef94a7ea4219a42e9caa31913b9abd10e8f0d56360f1263dd26eeb83cd7faa8a05214146fe5f17e77c1aa2d6dd272794ec12c5f0ec41a4d579cec2f5eff0e894c05d6049c0d446af6c10128ebbbea066316774bb79cf6e2d3357e2bc0cea0eb41ab3061df5b42169c907de37bb4e9917c4152afbf14e896e47aac67fdf274f60729a9c3da2f1d05ee35893e3a2bfcf20fa42d92b7ffb2b7f0113bcf54925a9ac29d37c2b8df9c22baa428f519a4cbebc796deff879e7589e3d65abfcebae41d6d5d806eeb1c40a5a8e833b24284b21f28a5daa74961dae079e4b5b58505c2bad188b279cfb31bcc4eee778de87130f03f046ba55bd23f84ebac19fc2fe014f7439532ebcee8b6ceb6bf6334ae217cf5
  | 8, 7 => 0xc2b1d5517fdc68fcf021d93910df73f6ef757deee8444db23d3dd19c8b01974d7d8c6054f02938da949b2bb814b116b538fd64930a2af876c55bbd803efad4b2e09c35e4c4bdef415146fcdee1f85f0d6f383d58e00378e361ff7d717770678a3b0f45d7e088cc382e7d5d0f2c366060873e3a101676f16ed314afb3adc41a51f2e577e7f87c5fb6215dec33561b2b8062284521d7e475b6f74df806f441369c167b383956a81c4c9eac17c44a3dbcf2141ae330e16aaa5dd5563ddc8cf587107c28e8c79294d6c5c781c77d155864365567ac3a195ecbec34e0d33f16c52a0dfb575256156edbbf7bf8d12c1390ee5505003a0c71cba4e085d85789abf872f2a2988827b978033e78c04e8b9c3bd4d0abdff0f7c02a056f2150efb51c8b227da270118f446b7bc57c073685ff99c3c1539f6d2da4857073c12ae2d48ac56e10e8e92f0d6c9b26093c0915df526afe015ca3772702c9fadbe3eb017f170315a1e81a63d4d524cef4fdf85e87bb265c9ba1d4931026d8d34f253ea09942fee17db7db6553cdca38d8ca80bfe4c2b61431652ca1809dd26708cc19a21abaeb785303dc7e74dc017d641a6c0d33206554965b90bdcd5b02aa42d02b36397d3821505111d607f771ba586a1ddd63bd5d29af74ecf98c46ec22810a2274885a793268963759eb0d330126e45f8e7536d3641f762cc2b689f09486a4fb978e1d136f8dc6de95c951a3f32cdf3f826458e4344ed0b6ac13361b891917e04f6ead6acba618e7ab0c944656662d69ca3629c1d699a6368aad0128ff514e1b674071fb51dedba4080d9f8c00d9ada70d4ea346d43c134aabc4e30df7619cb03c95a5fa0d28bd963eb886b97328ceb3c8d7d2a46880ddf20de59f243aac1802c347c457aa8900bf44d41011f651b1d4954144f6a41384aa0e1458c2032a3d76bcc2434155cc185bc60d892e88789ba64ff8c99dfe22958b7a1ce013fc6fa3dbb4e4d6161836b7de228120ef0c64e679898977c97dd0fe3dff98efb5073b520612ae3b4a1a95ab74092e27bfad17b6f71a37bccee341cdd1934301631983c63bbf268b55fe334163ab2b88bdf270afbbbdbff076ad803ef7f9660e561305828f8f9dc59367f6c90594eddc89f3f8a26bfaed23b699b112c2519db6d915cc021f648055c68fc6fd5c87ccc5209737dcaf275fa1bc91fbe0070cb19a3f3709802aca7d79633f44095ec23e0fe26e931ae112842b3cf3d94d8685eedd70f71a47fe66edc7a394886a9ba93134da30c1bf6f14174ec6e915b947f94a66c81299ff1449fae29225fc648a7d95a6f3ea9194e69c10484bd04e119e04d98eeffd78393596f5ec1cebe1fd9640e37e1e2aed09786737b2c5018e29461a3a555196bc3c850e6ecbd14ee6deefad9ed958470fb33025416237a609f23f65fdf813c6de9dbf462b315dcea0
  | 8, 8 => 0xd8e09544443786b53f36aa49cd504d1ea566c817bc6339f6d3f633fa88fb9ade012a6a03381ab71722beb150778b538266ba3c3df29ddfe8aaeffd0788aa217d9175238925c097c3009dd6cc9107d66564beebdcdf48776e14bdf0d86a55a570bae910cee1aec5c2f7ea9780489482b49e3bba1d0a7c7fe486ef0afa352e7f37b65983f704dad1fec770ec769977d5aadec5165565114e9250776a2024600fb67bf8e94f9ed1793570f615e04193095a4de9cd3c9ff9312edf6abc4845dd9ca75bc906c06b17d672dad563fbb9279db49d4578dd7db0715b86a56ec947f6b0e9bb22395e0ff58b72fe0e357433d8d812119f53676ba417dbc553de66cd53023a852e3829c164f97734eac3e93c3d1534b7b65a1417238d20341022bf11faa0e4bdeb5c0a012972fba5e632fa216e6eadc14c4b17f03480fcdc1dbc0b69bfa111ad96b6f12c3e625717c87b05a09aa135f0c66e79d30fd1531d003600a7924d039748d1d872cb0c1f04538fc450e216f8418f47c7eef5a5fe7a24cc4f666ffefee27cf8fab02bbf120c1a06e31aff30be612ec5d7a42b8e0545efaa36fe7b871d2409b19b21d25b4cb3f02e305ae90c598254b48f3c012ce6cc0d86031de484ef9c9f651732ff71a2263c3bc1c2f06584bbbbafa51e71f6961165d38087b8eecdee9dfdd268bf892e501e26fad086ed5527d4d1076e72599d826fa4d83774e0eee610b6532559bef8861dd3b7cf1b4115d7016d52d26917e09a41204d73b763b8342ccb0dbf9b5ff941ff32a18e2954978ef58c8dfaa1ba69a129465e5702b2830770bad728013dcf5476dd0bc5973da102fa06b517cbeb85f1cd232d75977bfbc9d6a6744789ff74531e8c73764fe5757cda2daee6b5e29c986efe98464798b95c3f1a3f2ebe555db6b3eb677cd81a901e46d6419c15460b132214a0dc5d4be9b724b365c080c9cd3c236aad2bd4562fb8fca38710748b7df4502069716a5ef20ce55798ec4e132f3851af243ebc554ed93d61e34d11a05ce3c3acb134c39cdbd40fa301ddf746e4b360d19b0edd79ebe40f36a16351e01fdc4442e72b05dc4516a7302ad716ef760f118ad3489fa9a2e75d78ba786b6f95f2f8f113a579ed4b3de141a0bc69a5a3b9b0b303e0bfb182705db9c1ada584a24e0fae15a689f1b83cd48d53504269843096e53137e34cffcf901701e88557ee0f6d29c9600fa39fb557df56cf056da1e7a0e1d321fd6c4a61b62ad3312bea828c02db712ce133a124e2736f8ab5a0fb0a3a99a5144abf1cd22c35de6c7387419d48f6782143539feb1b1f4a5c873ec1c06d3ca61e10716304d8f815623b633599813fa6f89c9ea8da6a75f034061f9aafc47ab74f295b44a4a072c5c312267906d3046b270d7771724f7c287dc59edf5bf48c889e34587eb0067d9ca05c15bd5ab55a578e3f693b
  | 8, 9 => 0x11c2ef24c920c26271aa09b2f99f40c804ee331a0161ad5c7590693f99dc4fc4f0f156273fa783cd4ccfa75dac20233ed71f136d6787af48198a962c3c51e4cade4d88055b701a64619c9ec5f7a78e756910eadcf5f8519ae14d246c2ab33c51b130f689304f8de94a28baacda9488527cffb43708a64e197d926aee738d060e79290353f1de26b0bf2c23de90bbcfbc51d5cc3a3f598ec7078b0da3d76a4e44a378eb982177fad75dd07386f60fbe265514053230630ff9581f2d7346666b6256453f9149766555912b4c55b9b31eb1c0562bd6b9bf7d81ef945fbbcdcf5a2ef01b87cd97968734656d24241de0570177575659bc1c3a0a5369030f35603783ead77aa00968c7d8c7ad8678060bc59f01795b21c882a723452c670741c8081fe4ca26c2251b1652d3ce2fe2cd3bae5cc07f2a19f23224a9a28ea6c23c6ff90f7cf589a938b8b86c6d12ec5a4df52f0c324e014c1d3c608367b7205d46bbc6eb29205fa9bca4fae6a5768bfbfcb92e70c2565e6bef3398a5347371424448fb33c156723536b521ab12f5abebd20d51cb68680afc12f898008c5cfc34968d14461bb105330d8000a801a1931b890fb624d350193ef6509946cbc821e7c018967f4689a491f0bf8006ad6378a2b26ecde9c6d94d9f1b44206506d620f2256d28d1a4b792bbea584ff8e4713544c11f1afc446f223e65d23ca3f13c66ac6d32f068c2348ca57ecb4c94622bcac6183a46980db9ce5d108662d75883b7a43ba0cb6116773669048f38fda1e7207c8acdf22a72454d531c34809ab137e90ddbb1ba6a8b262cf443e41fa23c5f84bc7f9b0b9fb0ce4386200f41fbfef1ea1a908656db5bdc0d648e7ca00b8b97041a41892d3a747d9433e46ffbf8cdf62bfdeb94541f33fccacb5929b68af40c07e51972adb69d1f3726b50218faf08533eac4e93edb05eb6697de1562cf9291558f10a7a797281dab71dfbcff1ac063dd0262710539e33eaa17671fd78ba628d84508f09d6b74e1e71f39e63240d165dbfa5ef097fb4bb0d47e8d82726b0d0bd2f2c529207b746ffda76f04af26ff1362b57bbae141ad0cc839d017e1127633bf818c8e73a0e885aba757f738821b3e8fb61e2557b59f25dea5016adaaa3fed0633d9bdaf4088cbd686b69d26dcdc885a9dba91e6936d697a4e1c3d530b4ca843851e82f40b74059bdcb23fd6af373110242e4532274571298658d85dce9a4ca636c55b11cd0338caa4559c730c47ff16cd9894d4497cffb7c996f3a1b8ba896f88da9e30888145cb8e8943dc519762eefa0a57a3185205bedc23195ad550cc2c8d508d8a47efb5906163afc0ac88bed38ad816a99eb90ec90cc7d60d10cd519462024b867a97864613462fd2f4f7e73cb90a5b8b3ed9b5f08c5613412e950965377097576a6f137e24d808154d83331de248644369
  | 8, 10 => 0xd423da8df497bce60591d69befd401b1d2b50e0524eb29a287c27ad42adb9b64db6f13d8ec1f5389c5eb11f08881b5b466c0aab4b62c372a535cb2634a0ecaf92f58d2323edaaeffdb71be8dc34336e15140b54995b2aadd1d37aa38be54d2488ba0d1615051332ba341261a491b79295ac5d561b77d907cff9ff84c19162553edda12bac12f7f75b7053dd1112fc60a93d9ed09c716861888f22cacb930c48bc0ad0ab0d154d14b3491b005ca978016ec9edab1169eb7183a0c7a34c9698f2d0397e664000139cfbdef5b428f248fcaeae22d14b68332c5db010b518c9d2480cfd97184a52d63ff38386f9db48a5ef5cc022ea36b3b6c89d0df98d0f4baa52ba162e2679d9ab88c81b7a0ae34c6804f03a37189f0a2e7a9e371091fb222098c11a16ed75e4d9554e1c295c3945a0e6fae006adad3ed9360ffefe5e0ecbb6a164d86efa20d25e40961f26c173dbbeb6a8ae6b615644d541a4b636fb8221ef066e35fa7e7270aa92fe9f8d45c1974abf868be771941339f3a3cd702194793da1fb93d6f506f191129adf0d244b68e3f74b8238e7e8a7add3bba97fa4339e53c19f2b32b01fec4fc2b95a480845984bd217ab90d3c39a7e50edfd4dcaf0a96d5e7e70d56bd465f5cebb81c9657049b73e67c915419bf32a8dbfaf1ca0da979703e443fa8727c4f7ff202b19843b766d2a55a7353155007acb8ed2da1825fe80ac25a846d9c697d2a6c848ff5c608567826423fe321512cca7fc28f3ddd561752ed10412f343a2c57296298d7c206a153eabc697980199421b383ef77e730d0cde464e4fc88725f09d1f09fc366464f35bdece3ba2a6b30a888afab932858ccc9814e66de285095fd449883ea8e45d4cd16a3debf200141429fb51241053d09a559bfd6605215a967317bccd9cfe521a868c3ae4226da7d0b83a0d3bd1d9123d60139149b26a6dac01f219c4f0c627171b536da3a45ac3ae65f4f1b09c8a12805c75f3ab210eaed726cc8b605f2fdb9d8bba26628a2d5f8389731b6e49c51eeeb68f323a1e87a49f0bb6f5d23800b10d2f473ec42aab182489abf77c643a325970dd98572f1211840a0d521103dc41e3a8509e410ec10c7778402f38085468935d2970217413db8d57e84e4dbd128e9ede570ff3f7ccc8533dffbde008daec4eb15986081f2dc3e256e8e4c4cadbfe08e0c0c514b583980d5a7f6f9831a8831cbe5d78540c89ff65d1a771f4197d6e12af4f91e85b656d2e12a3690e92c7f5ce5a771d3723e87ca0d7c19336a023f2de574b5b8e8b8f25a0aac0280da982b33ddfd0d6e616f020389bddbab147038d95805ceb1cc6eecb9c74723e03a40851b5bf5e583d9c48a5f053d9940c32d0d20cd2848c445c2e061e6410aa4f121b1df3b411f0183cbed589aeab8bfd4678ee2333bbe754cc48ee3548050a2d1e1b020f9ec
  | 8, 11 => 0xe90ddeef12c274fb0bcb535b950aaa68f41852044148530f9ffe9849d91b9deb3d89203cf9c7a425133923d9aea5b60b61ad939ee324fc08f517073aa4af0e9a5d85ca7aad9a6415048005e58eeac7f7505b800f9c0552680085e9f505339a69778f1bbaa5728a3b752053960cb14a8da26d0f803634839cd6ec16155bbfe2de00ceff90df34f7384881ccc2632b0bac67c9ecd5e3bd6d95ac421aafa810af09630ef387a931d32161eb9342862dcfb598cad0832cd56a9542dcae1580066bb0494a3d368e8a3be870737741dfee4ee56c91dcd7e92ac9ad54a258da390b69bde5b306b0166c1ae7489b520a4ee76805710ae48b830321edba55efd10233f0d1866071ddde77d0efe97744a5b2017b22ed425ed81d382ab878c499204e54ee111911381ecca4194fbe85f77f528e5a1c90c9936d66a6773dda99f513bbe783571684f1fbdf41d75adcb3dc8a108f8f88cafd08cfe99899ba488fbc70381bf1793397ae89a8549244bc903c5fee4796f046235303e2f26e5c25f825352bc3c14cbb2839dca82099a467f66ddf4441ad39554fd680fc386d02c6c2a1fadc918d37738df28fd94e58555b3f4de23a4fe1014a4dd3fa571544c6ba734d720ad9351ff01848a1217ea41c8c3fa8c5b9e681a4aa5fc5707de137438de40f81859c8f04b2a1915d3025c9a3ad1fc08bcb99083ef7b0af7bb6a2ff2ef0b915d57376157ec45f49ee8c7278241077e78da9d3522363fe3557db1de87f4f5502d30f89c63c3b0cd67d5ada8c08f959079e2b8ec09d673c2a53eb52af500869c3c9099668144ebb775989cdd04769cbc3227630e29645f602ce4457f98d904852a6b7e723a4720fd4b5e4ff04f0599bb2058ef5e337f024b5726587007b12d1b439a59e71d1871e4b1303c6f1cdc679cb3e1523769d2cbe16f8dcadbe233e6161bc72b90c1e7652fd5bc140ee5aedde342b09f03c763841555e990a996285efcace3f1ae1117d1bf53cad9303b784d4ad21b574b3676cb95f05868f618e7033ca1b7071a269e5aed52c9db40e99963f4217d8439f396bf2cf21de878b1ba3ef642d10595568316499a99257480b070ca0b65c7a38e0eb35f8aa9733cdbc78191c9a1d5cfa7f1a21f455544b8467e6bc7d08ac39d310ab875301ea1efc3f365724347d2b6e56c49c704eeced6f1690ac54ad6de466b66b76ebf8dbdcc5c1de3dbcff71616c7f4d0bd321e42eaaaa72d499486c8fe01a4326caa35303ad8ebf97233659a70c0adb5c0b7cd3dc08fe766c49e4a97d1e7227bf72fa7da8ea95bdb602cdf5fb698f25772c74bb5adbceb290db499a2caef500a410ef767bf2eef1a202b5f423b11c352bb29089827db22721a7e3166838a9b286bc452da1650db1d739f291abda43311ffb06a74817399e795c01de3f3bd1eecccaa7aabd0ae83be5fb3e9ae11744
  | 8, 12 => 0x8b6a5b799ad3b628cda13101b66877f65e1b5b0c5804e4a2ddfc608ab1dc4d89e3ec75b35006c3f442433f895b9fecd32724a08a16bb6a7406292e933ec7bb0997c0ed2d3ce7dddbc09e2d0112c41645d7c15077fe91d9e21b3b7fda4c858ac5ec51aaa6908f129e61097a1e00d6101659a9c273d265be1d824aa882d5bcafa8e5995ed64aa5ef9b9ea5cf52ded5a7a2460c944fab89332aa6de8fa2863011868c3f8b361496a6b225b650d7302af477ffe27ded70d2739e8572b9224797a14289ddf76de0e551b6071d3d2858b40a0abc889e378fa9d959a03b0de637a3c76ec89682b75512a942e25fac55eb7057e0891bd1e1b9317a44468467ad82fd3517a47d7b3cdc582ced7083c3e294a66f45c7a81e5e1ed690d89e4f97a5b6e06e4ea4f712982464b17578816c0983c4f6f5e42714e1fd84c22549e89ca44826bbb72ed361dd30a6ff18fed7afc11984d655f420684baf99a7497613a289c4c4ee3c0d86562f7905c2d247fe32a71eff8b14891d67122de573dd5826d053aa2e81f97efba144be36ca5cece6c46868c2906ce41fd09e0276cd68eb9530e8b7b4ca22f212d6f7fd7aff9c2ac3d6272b465d2cbe1cbdb7382a60eec92f743c56a6b589cde8aa4c37fd1b3bc7e1643d004cb9e7cc30e7d71c7cf7e22f1d0e77a73df621fa6517efc65169ea15917af5f1dd7102d13726e9a340fc1ed466ecd39f687be274f314b0473e028e7ce3bde564e52ff9ae0928ce4a4f30069107c538d9545abe722b06aafdfd99804cefe16728aa37b0fbf3aa7c2c18e7a6aac598c018f3c28e1d225cbdb534ce7582128c044a4789cd01a4bf0fce018bf8a100545776719b9af62e73d5fc4f782d067569e269e3227500de521ce87658930bc8a6514861fcd9734d928e996db5d0794b761afc752088511cf65d8c116812f61af295cf0936d6cf91840bbb1336012fe1b89ac01f860e69b973f24347f62e57201122df4667e0e2aea8fecaf1f8ab26d3cee56ecea76f0034eee355a3b480f4f3155cae31247ceca49858366eb28cd0ebe970584349f0489ceed0bf933c1167330904beb1c5bf9690177dccc405b6a25c9cec6a41deb0aefc1ec8b3ef11de774e98248b9c46dc7a53ffa5f608d3f2fdc084323946501590044af23906e76d2fc7f25b04df6449502f470b3f425a686cbcdf3cd05e301f86fe7020da5149c60111d28184eab745a58e0a2d7fb8f733f132214f55ec420ce41331247db1f2f225983ddc9dda0c085c5d03c3d5824c265ad0c5832b89796a6f7ce55b5e3774cd36996be532b847b243dd8bc6727a3c841b3f8aa2b1f595fbdb2759441395d05236dc299207561b8d323bc4b4d66720cc8de765d2e116787f30b1065d2c69afec43b34869601af70a9ef153b2e73b1240d66dfe3048eac5c14fad13a740a73c48f3477f75f970448f
  | 8, 13 => 0x1a65f465bdb1c592d8402044d495e4ccb23dafe269d801d6a0132a3efc679245c861c20ad595269d8973aad157b86b82f662f15df8185a305c547045378658b71716fe238b632345c318a7cc53ddd6f54f9908dbabd5d25e83cdb808af0497149040771edb95cbc4873418fe9f4e125676910c0ebff8806aa8559a14c334678f4f3143c97a4605ff21f20aa542f20c7faa3d15ce26878e0c103e1432cdbd913e01b52314d36417dffc2ee8de44cd11a64fb9547a261acf8d03cb69d53cd47dda93b84b2c8225f8af9112b2216da9c788cbd7889c0833fb529209f773fddaf20a3bfc14c61a3ad211742560d6e8851a8506e3717780c1f9846b0a41ebe4e36d3265343ba6b813daf8ea3497f077b8e2657b9da49c2366b8b0261095fa1004b92c0373f91a39cea99a81fa671529238d7318789cf5566dab9e2f0e4d1dfe5e53743b8574720dbbbd8809c3262332d938febd74e3ff6cead38c65683146d42ab19209e4d630296c0e2cd799f9695e4562b830f30ea53029c046e78525559922569835b87a8d8295aa69db57e7f79ab10fcf62fd9f4ce40e441a56ac71c48a2ffc528605aa12a141302c6c7a132a5371b873da04b4596f406182167d315561b196eab5ddb6935ee7c10a7c291bae7dcaf42bdca2c4ce0bad632f0102a47b8c5c70e523b92ea910bed772b1d51da0b096533d3314f19aaa188392fdec70f99816f77fda729903ae4cd0c9020ee079796c9c4e4e6811f8847102b3f7ac5b2ad6ff17b8c330880cde8a34c5f836e1b7699a6a090528f5fbaf26861b69389bc01dcf3317495b04e7ea6ba0e0b68cf57fe304c4ec16116162dcaee6ee2520713be3424dfb947f592795fc3b87ac9d54d0e1b6afe7f98f8f68112aab0cb866a3075bcd04c510d3c58b0a9509587febf7c91b634e62898600ea26aad2b5d910e6da705a1efe84f9680b22f43e4a507ba16bf749c3c15750fea8f4bca1159f7f312a6de7ff0fe4cb8b401fa3643b249552e960c32867cf2ed59e64a045966526e865747031bef1ab0e500d7f26cf81c35e7c823fd3fdff388dfb06e4ac701efd527edf131c74b2518468558dc38e5ee019edb5edb113533c61b5300c5e77ba594b9726918549c44136abd86f0e218e4066293d5129998a8df30b077edf7ee51f3aac89f41a22cf54871ac77c0884174410e4f499e7e0a877b08c84c59feff60371605e8a8d3131e8cf37c7514f5cd2192b6b8d601fe5cae5b30753e2a79086b903ca7ef813bfb069228a96d2154b937e91d5ffb84f2d83a015aa4e670a0d11682fef7b881f125ff98dbfbe4b79378dd982a99578c3be8e01b90bd74fb50736e7f5bc1dfe51ad577789fa071a978a6d2e8cb7a82662659695fadf4abcbb16e12d1d6247d645bfc282cc41d2ecf44dfaaf53bb6d9f4d860ac71b1de07fad1318c817d256e50aa2
  | 8, 14 => 0x40080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040100200400801002004008010020040080100200600c0180300600c0180300600c0180300600c0180300600c01803008010020040080100280500a0180300600c0180300600c0180300700e01c0380700e01c0380801002004008012024048090140280500a0140280580b0160300600c0180300680d01a0340700f01e03c0781002004008010020040080120240480981302604c0a0140280540a81502a0540a81502c0580b01602c05c0b8170300600c0180320640c8190340680d01b03606c0d81b03606c0e01c0380700e01c03a0780f01e03c07c0f820040080108210440901202504a0941282504c09c1382704e0a0140290520a4148290540ac1582d0600c4190320640d01a8350700e81e03e07e108210430881182384708e1242504f0a614c2c85c0c01803506b0d82084189114829c5a6b9d88358693a5c490eb330fa9bc1cfc4cc8998000158b12844af2abcea30e453953e5ca8b122409d3205293327cd931a5c68d3a6d49121fd2a9023d18f1e5c39b2abc98d4a65c951264c9f2e9ce8d421cca52a8d197227d38b2e4c9a73214ea70a4d4ad3e04a910ebc98f2674ea90a151a33284c813a7c59936948a932cd99b1674e975e9d09f4274f933e3c9950e054855294f8b5a64893423ce8702a4a8f326c4931a8cf950a2d6991274587564cc9cfe75289364c5a31204eb421e9be0b8bafd3b92f908f8af3bd38fc96d4be8dd4e650726bb472c2843bdc4ba826c486fda89bfb8fd9751bd596f6d7b7c13e56e0298d5adffc8eb213e2fc3fa9520699892647e87a152eb9f4dc47d6f023f84e2a4ba12a8c1b20221067b6a08e0bba277e66f291df7f1b43c909053009067cd527599b87afceb6d84229aa59318adc24d351e79b66f4f40da4ea681869c1ee3dcfc02bfcd199831d4e310de11ea7fe31ccac445d2e1fe5bb0e65d9bfe9e4f8d6457da7afaef167df44cb03c333ebf20f776119ce5c82b44ac848b3f34e47444a96b787acbad5a68c60621a5b855fe58b0b45724c127e4006ebdd7bf4a5406a3d2098aafe79f86d20f5e90bb8e53997bdcafd9f4bb03bdae2eafebe1e31c5416872df6f8b76f41f54b3722d9028d21d3e1d1e5c21c3611579d8ce664920f3ad0ebe10bd8eb8ab9eced6df9c359886858c48fc1090c55746624d0f10fefa268d252cb1c9bf06c753fd8914fcfb5831092987081026770d52767ad4b661b745a1ec44bd2b8171a0ad01758e7e7e0658b606643da9b03445910a90b298ef21ef7ccd757979012fc6a8
  | 8, 15 => 0x2c14e0ab03e815c069fccfe57f33df9e16e7f736b9adcdee5e72db8fdbaeddf6e3b72db7ed5d6adb5448424141e90f507422e41698aa053826513407603241920b905902bc06c02700f406a00980bc069f8afce7d73da9ed6f2d6f3b7b9bbedbb23991e85502140ca05a01e80d206a81b80b4046022812c0670a77dcbd5dcfad8c238900873836c1520a4445015b029bf05f96fbe737b5244c4127046816408802400fb9edcb6dd41cc8d85fdaddb6e1810804efe623e044423afe77290d446a825a08c01e40d2000597000401cf7b6f211e454422605381c40c2fd067d11e5f9afd203dbf65fc047d7e082180e207b7f40b60112fd019102148e447303401018e812105602604a600805011a814a0b40380f400f80b82380fc066426605c025c15805405400ec0f026504889a817407303982181060b104e00d40640a4040020822a0ab04282280603b8058305008043105a81e417209020a0da00b80a901a09a80c404013102cc1324721b4045813c07203501580601e02100b980c086215502206c006e044018115409302828046d80712380e8c07000017a00f000a05020702901680904f602280002a60020aa410c051018002054400408a01900a205c03102445520501b002b40e60a052100c80b20700d8217410011400002c01f20a1020072c1408300f800741400d00101b807200500a802403209100b80b406a029001807409a05d00b00880080210090094008010020040080100200400801002004008010020
  | 7, 0 => 0xed8e947df66db11212ee9a2cfd0e898ba4d0f14cb8c3c3d892eb17f1ffd1ba30bcdd1e1a749430d4884026e349a984e509aadcf15f72d3497649989e294e30d5db34ebeeb8e20ce80c029d689b6bd1a88dec89c30e84cd0289ff0ceb80975e099af45b38ea32942d9d062947676653da073708677b99eb10d2685c9a3e2782bb8339ad2e74a2098b81080c7093db89aace45ce375c2e41f3c08f626dcbe1a1f133baa3313efb95e5f9bcb9cc1a29bbd90960ca4611445062be35252cea7a1b1d2fb696381816d507c0a74b45ccd1511f005e2ec1dd0109bbe5f8826819485f0d7225ab236bbc9c075e081497712f58433791bdeea30d3dfb8a4e330e2bcbe1c7d07bbb7419be9cd2607dd6166de8ac4ac71cab771e08505afd033907eeaf6a4fb79d16a88b2e26164ad6a167efabe9f6238a495693b0c20c2b4f9ba50a226ec0023c010fed33ea4e7861aead0693dfe62247d3565dacc929a86cc9e56d07d731ac4dbcf82b21ac260fd1f3c274b709d772764dc450740aafcbd4da1b952ce8706d933049187c5ce122f01131e251cc87c73b5fa434f6152ecbb53504e7d2acc971866fb62544d23c6d2e305ee449f17f36c6988fae0e5235425ce4ec6c260802ac5e21514af5d60456b19671a650a7994313c65102d722538c2974319c077951406182a4efabe394fd69aef3129333500b0f28dad8bde8d1a65387a605412adc6a3c55f0eeff7b739b554df865264da4a5262359f1178fcfb1328e8e01218ae9f4a22f7d90b567e641fb24300932aad7390490f20c4bbe21f362631e6723d2ca632b605cf2f74340b2ef389d6fa103be1903225dc59a7de2a262546c3c1dfe782ca5ee92b20297603c30285e5342a321d1f3ea068d2ea72f5b03c8a3ac9a6491a51b1bb352bf74b7b32059f06e40fad4088a686e7fecdf2c6129c077bfe4fa3bcc411447752666bbdf230e71e35036e87466b724a3d02cff34df4ac152b733c740bd4a13313404aacdd6cc221c7e28c0c509efc57581a42287a22a29a2e13f26b979ec40916c5e741dc8bb0d34a98fdee87c2cfb102f62e90cc673760447c0586bd5d050ff636dcfcfb950e91c774d05aafb117a970b55966337f09f5e4723010b2b862ed6b59b0d90fcd78c9af6c5ae6e19be747333a9f2327ec9ea20df1a320641560b5471cc0d5b8f24973edfb9c3357bb5f4235786f87ae197562413d68ebc9fb2718acd898389986598ed9926c26daefb58ab6f92a2ea9bbf2f3a64d77995c3b0b14f686bec14c79f473bdb23ab926a3352b7cd1a4698746d04ce0dfee1e76a4b7bd11fd9f0f2fb9f6af4a107366fe3b5554406d07a252e312570571ac7641c6f7ea764ae229ea674731a42063c11551539fdfe0b7b75e60bea3543cf0fde928e437b86e7a21595b8ad6b2b61c47e97e963cca12a187a434fbd7b20aeb1
  | 7, 1 => 0xd80b582fc0ad02b00a9829e0a482880a28248091027408b821a0858212083020a08f01e207481ca07981a2066018406c016c05981560548142058811804a00ca034008202200500018012fdbb7badd491ca47211e03600da021082e40a582940a302a8099024c091824209e8236089821c082023607b81e607381cc07181b4056014a058011803100b80090022fedbf62fdebf003f00f403a20e443500c8826c044811004620a2829c095027c08001e806801a8055014c05201060320084010219447010c02f00b8411302fa0ae02aa083823a07e01f207a81dc063019c050280047010803900980191049011502f60ac8164051016203700c203c0012fe027806e00ed025108801b2048e0b8820008581d203a002efe022840ae0230065019a053814c0350000a4b82840470032086000800100000f0214046201480300b4e0a001840301340220058204c82800a00d40290244083003401f017400b0048017000001d002402100940150008005000400300100100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200400801002004008010020040080100200a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140280500a0140380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c0380700e01c038090120240480901202404809012024048090120240480901202c0580b01602c0580b01602c0580b01602c0580b01602c0700e01c0380700e01c0380700e01c0380700e0200400801002004008010020040090120240480a0140280500b8190320640c81d03a0740e8200400801002204809c1482d0600c01b03b0760f41f842088118258560ac1983a0761142e2e40007b27b67be7c2dbecc6d9a9aa5ae8be8a70caeaadbaefcf43819ddf907a542444752ceca0579c98058a73480ac6f5e252c6b579ef5abe1073fe24a78e14def7735ee2f497599713d53b83a3c264e8f94938c4a602fcb52ab08baf3f556f39aaa271f10acd33ec49d71eeca8ab3b3b8966caed7a541f218ae964a5c8c1629cb4a2b55707b42d79ac38c3b5cfeb6633a0cf69fcdbbc8e90c7ac40590911bdc35415d0855c2b0ac1b3a7afef538467b642a4313dbeefd50959928bdafef9b5745525324a67710237502132f0a2438abd4271427545a312f2e5e7a6ace9024e31b2526849ba0af7d6edc14edb4fa393f04e417d682abcdcd205188f5a4eb919ba142522165714c5205962e1c203664bbbb1adf0bd918661558ffcb94dae5b91095d3ded8781a69f5be4df2b7ee3d08baf8d3d112a55faae82876c769ea
  | 7, 2 => 0x22fcd3db2f5bb76edc031c0c1c11c04110e703648d823580b482dc0aa82a48a822a80a58268094821007901d405e8118045811e02e80b702
  | 6, 0 => 0x1d3db97a801f802e805c00496050008000e400009100800054002800100000500a0140280500a0140280500a02704e09c1384f09e1be07bb736803510a317a01570b11c9c2f0d08dff0312f40202a3f096460f14d7
  | _, _ => 0
def mainPoolMetadata : Nat → Nat
  | 12 => 0x20210000180140001
  | 11 => 0x28270003d80420017
  | 10 => 0x2d68005fb00ae018a
  | 9 => 0x31c701f70812c0acc
  | 8 => 0x35c701cce01450bc5
  | 7 => 0x39460029280f401c4
  | 6 => 0x3c230000f80100034
  | _ => 0
abbrev mainPoolSpecs := ransSpecs mainPoolWords mainPoolMetadata 16 268
theorem mainPoolSpecCut_lt {k i p} (h : p ∈ mainPoolSpecs k i) : p.1 < 268 :=
  ransSpecs_cut_lt (by decide) h
def staticPools (specs : Nat → Nat → List PoolSpec)
    (cutDomain : Nat → Sig) (cutBound : Nat → Nat) (g : Atlas) (k i : Nat) : DynamicPools :=
  let ps := rowPools (roots g) (top g - k) (record g k i) cutDomain cutBound (specs k i)
  fun _ _ _ _ _ => ps

theorem staticPoolsReady {specs : Nat → Nat → List PoolSpec}
    {cutDomain : Nat → Sig} {cutBound : Nat → Nat} {g : Atlas} {r s}
    (pairs : properPairs (target g) r s) (faith : ∀ a ∈ first g, faithful r s a)
    (slices : ∀ k i, i < count g k → ∀ spec ∈ specs k i,
      Slice true (roots g) (target g) (cutDomain spec.1) (cutBound spec.1)) :
    DynamicReady (staticPools specs cutDomain cutBound) g r s := by
  refine ⟨pairs, faith, ?_⟩
  intro k i hi a ha b hb op hop ka kb pool hp
  exact rowPools_valid (slices k i hi) pool hp

abbrev mainStaticPools := staticPools mainPoolSpecs
  (fun i => repeatWord (selectedCut i).1) (fun i => (selectedCut i).2)
abbrev CheckedRows (test : Nat → Bool) (start size : Nat) : Prop :=
  ∀ i : Fin size, test (start + i.val) = true

theorem rowsBlocks {test : Nat → Bool} {start blocks width : Nat}
    (positive : 0 < width)
    (checks : ∀ block : Fin blocks, ∀ offset : Fin width,
      test (start + (width*block.val + offset.val)) = true) :
    CheckedRows test start (width*blocks) := by
  intro i
  have bound : i.val / width < blocks :=
    (Nat.div_lt_iff_lt_mul positive).2 (by simpa only [Nat.mul_comm] using i.isLt)
  have checked := checks ⟨i.val/width, bound⟩ ⟨i.val %width, Nat.mod_lt _ positive⟩
  change test (start + (width*(i.val/width) + i.val %width)) = true at checked
  rwa [Nat.div_add_mod] at checked

theorem rowsAppend {test : Nat → Bool} {start left right : Nat}
    (first : CheckedRows test start left) (second : CheckedRows test (start+left) right) :
    CheckedRows test start (left+right) := by
  intro i
  by_cases h : i.val < left
  · exact first ⟨i.val, h⟩
  · have checked := second ⟨i.val-left, by omega⟩
    change test (start + left + (i.val-left)) = true at checked
    have eq : start + left + (i.val-left) = start + i.val := by omega
    exact eq ▸ checked

theorem gbChecksFromLevels {test : Nat → Nat → Bool}
    (at5 : CheckedRows (test 5) 0 (count gbAtlas 5))
    (at6 : CheckedRows (test 6) 0 (count gbAtlas 6))
    (at7 : CheckedRows (test 7) 0 (count gbAtlas 7))
    (at8 : CheckedRows (test 8) 0 (count gbAtlas 8))
    (at9 : CheckedRows (test 9) 0 (count gbAtlas 9))
    (at10 : CheckedRows (test 10) 0 (count gbAtlas 10))
    (at11 : CheckedRows (test 11) 0 (count gbAtlas 11))
    (at12 : CheckedRows (test 12) 0 (count gbAtlas 12)) :
    ∀ k ≤ 12, ∀ i < count gbAtlas k, test k i = true := by
  have finite : ∀ k : Fin 13, ∀ i < count gbAtlas k.val, test k.val i = true := by
    intro k
    fin_cases k <;> intro i hi <;> try exact False.elim (Nat.not_lt_zero _ hi)
    · simpa only [Nat.zero_add] using at5 ⟨i, hi⟩
    · simpa only [Nat.zero_add] using at6 ⟨i, hi⟩
    · simpa only [Nat.zero_add] using at7 ⟨i, hi⟩
    · simpa only [Nat.zero_add] using at8 ⟨i, hi⟩
    · simpa only [Nat.zero_add] using at9 ⟨i, hi⟩
    · simpa only [Nat.zero_add] using at10 ⟨i, hi⟩
    · simpa only [Nat.zero_add] using at11 ⟨i, hi⟩
    · simpa only [Nat.zero_add] using at12 ⟨i, hi⟩
  exact fun k hk => finite ⟨k, Nat.lt_succ_of_le hk⟩

private def gbEssentialWitnesses : List (Sig × Row × Row) := [
    (inputs.getD 0 zero,6,7),
    (inputs.getD 1 zero,5,7),
    (inputs.getD 2 zero,3,7),
    (inputs.getD 3 zero,6,14),
    (inputs.getD 4 zero,5,21),
    (inputs.getD 5 zero,6,38)]

set_option maxRecDepth 32768 in
theorem gbAtlasPairs : properPairs (target gbAtlas) (asRow gbPos) (asRow gbNeg) := by
  unfold properPairs
  decide +kernel

set_option maxRecDepth 32768 in
private theorem gbAtlasRootWords : vals gbAtlas 12 0 = roots gbAtlas := by decide +kernel

private theorem gbAtlasRootCount : 0 < count gbAtlas 12 := by decide

private theorem gbAtlasProper : proper (target gbAtlas) := proper_of _ (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem gbAtlasWitnesses :
    checkEssential (target gbAtlas) (roots gbAtlas) gbEssentialWitnesses = true := by decide +kernel

set_option maxRecDepth 32768 in
private theorem gbAtlasWitnessWords : gbEssentialWitnesses.map Prod.fst = roots gbAtlas := by decide +kernel

theorem symWeakGlobalFromReady {pools r s}
    (ready : DynamicReady pools gbAtlas r s)
    (checks : ∀ k ≤ 12, ∀ i < count gbAtlas k, sigmaDynamicCheckRow pools gbAtlas k i = true) :
    Lower true (roots gbAtlas) (target gbAtlas) 13 := by
  have plain := essential_plain gbAtlasWitnesses
  refine lower_impossible (L:=12) gbAtlasProper plain.1 plain.2 ?_ ?_
  · intro a ha
    exact essential_ok gbAtlasWitnesses a (List.mem_toFinset.mpr (gbAtlasWitnessWords ▸ ha))
  · rw [←gbAtlasRootWords]
    exact sigmaDynamicChecked (g:=gbAtlas) sigmaAgainstGlobal ready 12 checks 0 gbAtlasRootCount
def partialCutIndex (ids : List Nat) (r : Nat) : Nat :=
  ids.getD (r % ids.length) 0

theorem partialCutIndex_mem (ids : List Nat) (hn : 0 < ids.length) (r : Nat) :
    partialCutIndex ids r ∈ ids := by
  have hi := Nat.mod_lt r hn
  unfold partialCutIndex
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

noncomputable def partialStaticPools (ids : List Nat) (specs : Nat → Nat → List PoolSpec)
    (g : Atlas) (k i : Nat) : DynamicPools :=
  let pools := rowPools (roots g) (top g-k) (record g k i)
    (fun r => cfDomain (partialCutIndex ids r)) (fun r => cfBound (partialCutIndex ids r)) (specs k i)
  fun _ _ _ _ _ => pools

noncomputable abbrev partialStaticCheck (ids : List Nat) (specs : Nat → Nat → List PoolSpec)
    (g : Atlas) : Nat → Nat → Bool :=
  quickDynamicCheckRow (partialStaticPools ids specs) g

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem partialStaticReady {ids : List Nat} {specs g r s}
    (pairs : properPairs (target g) r s) (faith : ∀ a ∈ first g, faithful r s a)
    (finite : 0 < ids.length)
    (cuts : ids.all (partialFixedCheck (roots g) (target g)) = true) :
    DynamicReady (partialStaticPools ids specs) g r s := by
  refine ⟨pairs, faith, ?_⟩
  intro k i hi a ha b hb op hop ka kb pool hp
  have slices : ∀ spec ∈ specs k i, Slice true (roots g) (target g)
      (cfDomain (partialCutIndex ids spec.1)) (cfBound (partialCutIndex ids spec.1)) := by
    intro spec _
    exact partialFixedSlice (List.all_eq_true.mp cuts (partialCutIndex ids spec.1)
      (partialCutIndex_mem ids finite spec.1))
  unfold partialStaticPools at hp
  exact rowPools_valid (raw:=roots g) (T:=target g) (depth:=top g-k) (bits:=record g k i)
    (cutDomain:=fun j => cfDomain (partialCutIndex ids j))
    (cutBound:=fun j => cfBound (partialCutIndex ids j)) (specs:=specs k i) slices pool hp

def partialWitnesses (raw : List Sig) (rows : List (Row × Row)) : List (Sig × Row × Row) :=
  raw.zip rows

def partialFaithCheck (g : Atlas) (r s : Fin 152 → Row) : Bool :=
  (first g).all fun a => a.2 == pairSig r s a.1

noncomputable def pSetup (ids : List Nat) (g : Atlas) (r s : Fin 152 → Row)
    (w : List (Row × Row)) : Bool :=
  decide (∀ i : Fin 152, bit (r i) (target g) = true ∧ bit (s i) (target g) = false) &&
  partialFaithCheck g r s && decide (0 < ids.length) &&
  ids.all (partialFixedCheck (roots g) (target g)) &&
  partialEssentialCheck (roots g) (target g) (partialWitnesses (roots g) w) &&
  decide (0 < count g (top g)) && decide (vals g (top g) 0 = roots g)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pCert {ids : List Nat} {specs g r s w}
    (ok : pSetup ids g r s w = true)
    (good : ∀ k ≤ top g, ∀ i < count g k, partialStaticCheck ids specs g k i = true) :
    Lower true (roots g) (target g) (top g+1) := by
  unfold pSetup at ok
  obtain ⟨other, hr⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨other, hcount⟩ := Bool.and_eq_true_iff.mp other
  obtain ⟨other, he⟩ := Bool.and_eq_true_iff.mp other
  obtain ⟨other, hc⟩ := Bool.and_eq_true_iff.mp other
  obtain ⟨other, hn⟩ := Bool.and_eq_true_iff.mp other
  obtain ⟨hp, hf⟩ := Bool.and_eq_true_iff.mp other
  have pairs : properPairs (target g) r s := by
    unfold properPairs
    exact of_decide_eq_true hp
  have faith : ∀ a ∈ first g, faithful r s a := by
    intro a ha
    exact beq_iff_eq.mp (List.all_eq_true.mp hf a ha)
  have ready : DynamicReady (partialStaticPools ids specs) g r s :=
    partialStaticReady (g:=g) (specs:=specs) pairs faith (of_decide_eq_true hn) hc
  exact partialQuickLower ready good he (of_decide_eq_true hcount) (of_decide_eq_true hr)

theorem pFrames {g : Atlas} {test : Nat → Nat → Bool}
    (checks : ∀ k : Fin (top g + 1), ∀ block : Fin ((count g k.val + 15) / 16),
      ∀ row : Fin (min 16 (count g k.val - 16 * block.val)),
      test k.val (16 * block.val + row.val) = true) :
    ∀ k ≤ top g, ∀ i < count g k, test k i = true := by
  intro k hk i hi
  have hb : i/16 < (count g k + 15)/16 := by omega
  have hr : i%16 < min 16 (count g k - 16*(i/16)) := Nat.lt_min.mpr ⟨by omega,by omega⟩
  have h := checks ⟨k, Nat.lt_succ_of_le hk⟩ ⟨i/16,hb⟩ ⟨i%16,hr⟩
  change test k (16*(i/16) + i%16) = true at h
  have eq : 16*(i/16) + i%16 = i := by omega
  exact eq ▸ h
def auxPoolWords : Nat → Nat → Nat → Nat
  | 0, 10, 0 => 0x2801000010000
  | 0, 9, 0 => 0x380c02002080260a02408c02060160001f07c0f82e9362e86c8d91b249cf85f0c00020d426c7e0963a51688d72c04070dbc850850401d24daeb16802a7ccda68f6f77169bb2b5063055
  | 0, 8, 0 => 0x100a000030020080301e82d0640c00102c0580400401c09805012020080120180530080602200c0300801c04c0b03f07e1082c0710ec1d84608c17c350711002384789793d2a65a4d426682c0019c79c75b89c81c6dc7dd75b81d69f85d85f590efe9cd4050714a63fd5f188268cdce0a214c298f8b53ecf3b4a967953b291d723b145d201e85f9b7f662eac58963d0426392a2db4ea1c9bcd16d0a7246c0dbbd584e094bb01251fb03840c43579e2bd2b656a46b85112c31373b563607fa3037119fdf20191ae076a0317943e430f795880b5b80c3c7c617b2e0107e52f55814f52d2660f13ae89ebcf5060f4eabdac017831853490b5322c1a077728cf4b909cd7147324e2931d7eb12dd2b4f128e811267a5ba353a4b7afefe3ea75aa03d7f477858e2bae28013441e3a88194ecc4ce08f0d109b40a1081703d49d29a2a157b475e56119901908ac6c502d1aa3cef49019222a7a00c0aaf958bb32ddf1d364bd207d8968b526ccc01dd9131aa8c537b4393972410c723cb7711473275d44d80effd3744b5d0605b3e6e6e2eff405dc3cc6801637b6da64bead185aaa4c123631e0e975efb1e6bebb77a98e1c627b07863f034775f497149830e5a606e982aa390e906a1277442362e41f16ffaf044043aa80068fcccc99d501c684c48109362bf1772bfbad4019b9903bdb3267bc2d54cceb425d340d2c09c364b5f565bbd1d6456c15977db0d9de15707e10b9eea62284748086fe5de9657fac19a982951444968c862fa8869642460abc7279d4983ee4f80553218d37340784431470cfb264983e6852b7242b5d1ea9f392fa049863c41b5f746be41080fb4d60c9e357feae20e1851c086ad0f8579496800b2d71d79d885ee0f15610eefec9a5cf47970a091a422aeb40c9101634dd5d12b268506fcf40eef3c56270fad3a8d37b13a7a3c6411d6f203098b03dbeae8028de6dbd07539f142513361efb2342fa87a2207ecfc58da89227fb5af916b8e6a611c2d698758cbafef4521b0485232a19bb524082b658eff077b58a9fcd1105b86c6d9d3d10fc6729fb24936cbf860e296d0ff1045ee9ba3b68bcb6b7fa52d0b19bc940f30174209f0b1ec65c44cd832f66207e4015657373c96c5e3cf15c404367401743f5ff479684607da03641402094e5bc3a77be4b4fe4c5616beb22143b98684eb050a66
  | 0, 7, 0 => 0x3803402a02201101080980580200400283182d01d00500183201c81f00700200103282e00b03280480702e02c00c83102c03e03004c82c01380404802002401404003000801c0500440180180300600c0180300600c0180600c024048090120240600c0180300600c0220440a01702e0680e81d0520dc1b8400921a03709412e2a0540ae1843707a0f72044209413ffa800181e81f71c71d71b69c6df89e71d75b5dd7101b190c2a0ed17e11f956c536bc1eee18f711d293e528aa2f372407ebae05859d243300720fbc6a96b60eba977bd2f305b21c43fb0c8293304482bf29116386d5e0685d801448f712d005ccf3cf87601d5c693e35b9fb47a5591b0c999f43d878b90066d8c2a2b01c226b19378190e7021d17b858083247dd605e0373448a6b5ab86febdd92debcfd5155710443dcf2c3dccdf5fcd9bd7b73b8013bf0bcf47616998dfef081e5f1b485c6b06b0975700541a04b64ed339b7716ce7975caa3ac53b58470f005ca9015753881537e54bbfc7b128ba2c593017c90738d4f00e757a2d199283d85d01a75f23e5322b63dcac236ffdaa86dea8248dfc844de21816290e3c368c68a4010e8a4b6f359c98d20e2d033994f8fea4b16ecb026f8e762fc5195f25591f34d99b1de29e532c1a46695556e23cfb3cb4cbf9e86e310270ffdb953a720f106a0c81b996479b667d2ec0d8de48df183f8a38b801c915c0b90ed70147c391f3bf99fc235b0911888bcf065a98fe6b89e619dff4b154eb96cc67507658203f2cb15510ff75bc9b8bfa869a90b4f0304ff07bb0d7f63099d67272f1ea97b79f553995433b56e32a95460d6de55565df16b838707563968e1d85183d02e813746becf2241f8b11f41ee6dae5e941e07b59fec367478cace0579f50d10f64c5d227dbede346ff1fae8b4149e62d69b47a56a6a491854898bfd35c65f756a836a690018df9a1146c0c895783de8727a26a7cfbe411d44c5829961735d8efbabade02058b23dc25c94a3f1113c3ab7b3b293bcfddce8d3137343eeb33936cb8887722f1b94b1953bdbc4fa15f655ee98198e38dbd777ff4d4ec76b4417b1cb1dd704966ef883c25c93d48366a1aed662971567d827336338674fbe1331d5fab0315690ce1ab50153fb96a726d32dbbe3c29c2e7326d2d853f1226f01dc5a11a54ad5dc813e562dd21f49951d0f1efb6eda396ddc2222837bd0401ae2c
  | 0, 6, 0 => 0x3c01d00c206602e41660b0037804c02201c00500002200d4060831017009004401881600b0050026008e0000200140028042020000020003105b003018007300003002800200600c0180300600c0180300600c0180300601c0380700e01c0380700e0280500a014028050110280500f81f03e08813029052110220440aa1f8467080218d735ec42d68529276aa0a05a9332904082c69012c693be386e88cd46665e9b01e38e67d89c1c3a4a9ad475abed94b133084306178ae0e6d1ce43dbac13b3409d3106d01436287b7c624b18c2324c87ffefc10d587d555dc2d20e0f90df512e1dae37e99e8109afeeecc029adef2b71ce0f6cb8a7232a47df2fb0987eb497042442f5fe497b5c10bac529491a401d7e5885a88c3b7e921a06df0eb7c4d7576c0deb2de24e5dc0a71db784eb0616b7f1069719b511d838cbc3981469dd3e906b1058fd61c4fc0caef9f1707f91932ee2baddb3ddc0bc60342d62637739e189ce5272a7119b58b06611747ae991256f3c5bc7018cca5882e31f23b5aa343e910c00ea682b9dbd60404513b760d576e1b5c0730660419fb
  | 1, 10, 0 => 0x2801000010000
  | 1, 9, 0 => 0x90200303c0b802010180501015900200400c01ab456c02004008006c78953e3912b01d873ce3c91b4ba4be2b864988be1e273ee6
  | 1, 8, 0 => 0x600a40203806a0400401d02e0080b0180240440c0140300f01200f008080160180300601a0341c8450a42745b0bc1ac3707412724e6c4e89fd40688d17a6117bef735bf6f7c5468b0209916cbd322ae6435b348460ea92c78a2a1bd4174c1dd8f5ca9dc1f45d637f48c4e2bdd77e971fdae5f24df8e4daad49b1aca1ae90bd174fd414dbdd49e284cc9e43e019b3a05e7fa269e7dda29670940c8574e5c14c42ed7d79eb73bc7bf472ce3cbf7026c9eee4796cd5a7bc95030d0d290f10dc725e5ece9cf770a9affaa64f492025c33e5d2e5612d0fbaf347c54cbf26753bc37e2dacb10570c7a2c178049c01f6fee302c198fd06c31dd4bf17aca9834ed298ebeaf759d8711e6bd0b78b7a263b92335a9c29e495466cb2a743ce6bb3782b1aa4760d838553d912ad01f5a8e9a45866f21a86afd880819fc5de17fa780a23a87e583085388c8f6cadadb66749c89a4453299564eee4bf4fc2e294771bbe16fb7d0cde67f2053010decc34a0ef74362ada0cb28c698b33155706b6f9e399c56a11ef5c5bd958c0
  | 1, 7, 0 => 0x140980b40a40980d00ac0d80900c80d00940c80bc0040a40c80800dc0201e00400a01600e0120100060100d01a03c0881102504a0a41482905a0c4200470961ec450ac18c3446c8f320459cd31e2d900073b62fab6b37cd777e5afafd497f021c0681c08150f636cd66917cd22ca0efd6d980c55499d721441a4f82a559eec4b723837df7a0c74fcdc12c499504fa4f75f5776a15c57b8529f116e200878840d58679bbee1961731b2068ad14315ba4a0c5cc1f0afc774319e3e6fabdd42add571b34057b2ab0017d592eb9cfde5612d11d31afa8d0e45f2c760a1031f4e6d7f09b51bdab870bb840e5f1b855dd8e547638a6ee6ec5b569e4011904859ec60bd39324368a55471fbca13b260a1750ffc169de265a5c5b9a05b12d623b452229b06edd93d65ed4253605d934ef811ba66d121f42beea4aca84a51f0901e7cf09eb4b5c4ad676d764e6644e7c5aad51c9bb581cd0fd3ce169cac4ca526f2386a948cc845b17ebbe63082fef2a9a2049a9955604ccec05de2eebc2a09d17c007360c5bcbd7c2ddfe2b49115dda42d03c7ec76a09835a03b63fa8094ff811c0012ef615a925d1901ff9aa0eec90be9f853d3277513f5bd9546c629a3b1d9ded62d48de5b1269423508e2fe2b620f71a66862d032fc01fde2e259bab4cad131176b76cdacdeb2ba1358fef381db2a4878135806566c38992f5408168e0699c105f590666e5fd6896929e39b0135db963823edc935764978a3fa7912d3bde88f300996f60b5b199f5767a22b7
  | 1, 6, 0 => 0x143eca61cc0600c03006012831092154370b99b1835e68381d5bc20763f67a96c08ec41e1ddbaa0ae51fc01b2eda0a70d29822e93eaa58fca46
  | 2, 10, 0 => 0x2801000010000
  | 2, 9, 0 => 0x10028030000e0102a0a026090230081a0180007c0f81f03e3647c1172e864cd91d145ef85f0c000211691a00ac8d82137436b678b57876a063e72bd5095a1af6076d96568861b5b16f9e54986ec9122e1e1822
  | 2, 8, 0 => 0x58048020070020080080c0a81001e00106c0d0060140a00900d00c04013c020280900d0220080380300600c018030160380e02f0640e82985b10e298588c118235c6d0f025a4f4a01773487a53527582c001a089e7de79d89b69c72179e72175f79a85d7d7a20ed40130320519d1fbe805a27245b2ff0eec35dfec277fa5deabdee7037dc96f29bc5c7dc87cd0a578b5b6ad7b62f1d14dc644f39fbf70f12f13d5a67b73d2655bc5111fbef289a9bec584a5c8924577108621e00cf733fdebc2dbfce744041e8c1fcef9e5c3921f7e822867812d7a0f9c9985292ed09360802cefd287add6bb67c2802b26dde1ac995e6f434486e14c2938cf2ac47a909ad5b76d0d182b120e5da9236dddfc6a780ddfa71a9b93eb16256f27d100863e3ff4bbcb3e30831e2317eba7d2fdf51f498f785891ccd25c1f65d2aeb9d9269c1e020d8958dec5bea71bbd6723cfd34f5f7333eb1d0d894bc1b45c8567da679ed32429804e25bd52f9bd154d69f5216b872b0990e14034b17e0dfb469848e01b93241c37f9279755006d9312a0eb4659c1bf948929cb9e21d1195e2c8010183808bbedd7b2b181af909e462d087ffba61ee03ffdaf287fa94a61168b4508bb2777179dda6f0c9b09a3eeaea0f512dee27b13b4a605bdb728803fdfb9aded395ed1e640220bd642315bc6f1aebffc9443dab0cff28453b4c086cccd0e804b4239cc9ba20a0ec0e6c102811651e81dd648f50367199d9fac53df67eb1068e06885a925bc2d993508a668bedf082b0750be5a247539fde7af5d47c4227640195bc6f5505668f1a3153e369605e9e7cc3a896ea06aee9f850f5b1d066895b09037306bcf3117f54c9d5dc6e8e6bc6b6607c9dc52db7a09419205d9ea5f04c203d14da8d3b36e85fed035e56efb883bdbd383de6c7423bddb8cfa18d1bc523eea0561c0135e197ce26bf1e31e39da3d996d35366e88a09ddeaa517d7f6208fa15dda12080850d65f283adc349b1e1dc9956307000056a1a7b436ff49aff6373c195db8aff001d0082938fc8c6ba2d7a047e6de51e0342be819bae32b859af16301f4734649df156f716b48a9f2ba5295a90b1c897c366906affaa8f75131795a53ede98458299270778bfbb2679d12b2629f86a5e4cbb4fb757f2d1f66944121576434bdb1c0b30269369def8ccef1b2819479eb4b4ba4666ef2af3ca8377e73d115609fe631add6ea49
  | 2, 7, 0 => 0x20a809806402c01601e00000c0d00b801201c0080aa01a0d20380240d40a60d80d20dc0380301000401540301400300f00a012e0101100d00901300800700600500200600c0180300600c018030140280500a014034068110220440a0140360841603207810c250540d01b83c09d14829c538da1ba390750f12544c4a41558340015d7e181f7dc89d8997dd6de71f79bf34ee22fed0974469b35b111eaa918183da5ea341f939ec984aa87952fcc5adc3f48b4f027011b22b61f71f49ddd87e47b7a338b8e4aeae723de5c94f2f0321588013006ad01683ae340e49c77e53638423bc01e8c3e9c5dcc161084e379f40a0b4feb79afe335b7129baf1d4fbbf050de57c26e43e798e64dab29567569ca5ceea7ed1fb386e2e1c4abfb2d2fb6cf4b206b5b72823ba27634a56148598193220280c4a552fc9ec5f039cdaed869f0c2012e6fea0710d31162445f044eb994680f4ff5cae0531e18f6f449e013dcb3e70c70018c22db5df1cb63f412b27fb23d8b3e0e3a9168eba49e436f17c2558da364014095a0a65fd8db92552c3b3e0673401e4028ee8fe332e155e0994cd51a81797432c7bd3a8c10604ea7853e76b454063b97bf6eab38ac0a705922e8c98e70d4bb015747f90673f98b020a81a2c554e658ba743f64203c6bf6ee523baa9e60a2f36a78418fecfdaca8a001f53d9dfce646934ce42cbc89b522ff74e2aebb2eb1496d40f68f8937e275cdb29e17285da6cc3de15c4717987d405e2f7a1100ec593249ec5e6d8b8f5507edd6f34edc3303fb23309d64edb64545bcfdd8a84b2f8c9512debbb85e94c111666c0cceef3f725ba6af6a6b167200968a196c941740f1b873db397889e30f0c117d4521e7979c7bb0c06a9940946fd7355690a18b985b6f962b9fefa1b87cb36cfb834ebf4466111b03145d89c6f2c35cd49cd59ab37aaf0f303325e913ff34241ba323a7335888d22b2ccd5694bf497935f43266851ffa213319cea7a8d61006ccd9318b092638e641b969975a81df1b6acbfbe26988803086466372989737036440f398f4de7e2387c4c9e3551aa919d52ad34ec32e56e4b4a16ab8ff2f7fd2
  | 2, 6, 0 => 0x7403541a20d1060031012009401f007403601600f000c0000b804c01a00ac03201880c402c0000a003d00d803000603402240af00802000200a001801401a013003000800e00400a80600c0180300600c0180300600c0180300600c0180600c0180300600c018030060110220440881102e0740e81d04608c1a0340741182604c0a218c3186f3dd042a1253595ac93acaf34f82d9dbb8ba26c6b1fdb0368bc1f57a0361d1077d2c05f53932316064b599c092d3e0c0d811ea0b6fccc9bfc665f38f5397804e82ada1eb3f445dcde841343b0281a29e61c7d2069443da91dfe2fbcd65bf09e07fbd1e3fde8021fd9096743b2f5fcb47ba7c5d64ae76a5c1f80f8050772ce7df84f2dd25c77ebf80176b4a1e66a9cb751c9984d04ae74073d0a1a6a1fafbffed4353c1e0cd779021d5506976eb1241bfd29df760f821906469d2a4ad151220d30b5
  | 2, 5, 0 => 0xa800d601f8020500a01402820015e24fcd706cecfb0d300038334
  | 3, 10, 0 => 0x688400801000010000
  | 3, 9, 0 => 0x2808004088180781d0681b00c00030390720e47211c38e8e51ca39556b9200050885001edbe286be6ba6c6fa2b00e383b8253ff912510ae87
  | 3, 8, 0 => 0xb008000008120200340a00801583402803c0101906a0681a0440480200c03c0660101c0180300c0260640f82b0881102806f0ea1d441094172330720f11fa4249d98b3907e9750965d65b81a71d71b8028dc9bcaecb692f307cb83585502c18ee39e76ccc4b55ce59b1e90906412940a73f5093d1d2ca5c61700e9d89df26ed5e3d91647fd9c46d4bbb6ef3c853bc72b0703b5ba036c21bc3309fcccf552382ef13be44eed3d82b9d5b0252bc3ab6f8e014f58139afe54f145c38932f5cea7c3f805459c7033635c3bf6c74582bf010b16886f6b2f51479f46bd0ed5ce7c1b243190a8930579569aa7316b5c09fcca2b35265c65981bae4bce4b6e6bbcc0d8d991d11376d04206ef72df05dae7ea156bef4379dbb5e87e102be292848ff9547f66ad48f6cce808f2a6a1748b6a0e9c31962bd9ee6c5d2dc045ea841cc3cd844cf89cb1592c0c1d8b1ba281ec290d6979659f8cece59f95c26f7b02e485c206453040061f8e5611e6566d53014609c86b4fb4ce21d417366f1c640e4d38a90318e6d0c0c9fd63b5f4fae479850e
  | 3, 7, 0 => 0x9809706a04904803c01a01a01005c0560320340280a406a04303206904202f00002306d03008805606d06903106803001802804f0080780100600700600c0180300600c0180300601a0340680d01a04c098130260680d01a0340b41d03a08e11c2a0540c21b4640d51d04bc9e14228453cc133ec677ebeb3751870ca653410820dcb65b6afe7710caf28b342d3c9ae2f30f012589f48e0b5c47c33e3c02cf053c1c4b6df3873040e013733e0d63d7789e123501fed4ffc9bde0ba53dada67044a91f0491d9077a780a249ec68272a9e32b91228448778a61235f00a90a8cae3cae19d0fc5a4bd691df3c9d80f6392dd2b3dec87903eadf270a949bb0b7e34b84c8118387a689319069efe5ab0d27ad5aed8ad02b030a1c513ecb76ba4c0d50655abd09e1410d7ba8d08de18421394078649dc3afdae8cc98a53bea18d392439179dc6613b1e8ab69063f719cc3e2f014e3c0f0b873d17740015f1ba8d0e7763015d136b0461d7a65605dca9d525cec8c9aaff2a5afef508b53a2fc636fac9b36fbf284e0c32b8b836f2ad9e52ea13d78c421ba8b624334872
  | 3, 6, 0 => 0x1c0db00a80581a409004c009004402000003c018a06001000c0b01602c0b01602c0580b01602c0821042b857106a86e062511ca407d2a5587a03dad67bb3be112b16e36af6b2919db52bf6dd3f011aa1
  | 4, 10, 0 => 0x788400801000010000
  | 4, 9, 0 => 0x50060580405c1283c1504c1003e010001382709e1d8628ec362764eca2753cb1600170a2655ccaaa02630a7827d313d7ad1b0383024675dc3bcdc8396bc13b820b19fc91
  | 4, 8, 0 => 0x100c000188020080700383c0881601205007c0f41e008000170060280300802405402813009804080030060180301103807c1383b080138310680e61cc3b07e11e23c598b91c6428901342a658cc6aadfd801871781a7db79f6dd7dc7d979981b85b797f2f54f65a8e07e4d478cfd2bed46c5c02b871b50d0255864417e9a1d2ced800de9523b3d982d2d405cfe630f6293bf05fd77175a7ea34c4868bcd062edb5fe5425c751a2071d203f8b46b690847b71917d037625b5653c8ce6c21d6448e8e4a4d35c3ade4400992ab31fe0cce3247fa3aa8e7340aad0da94d0b0a1952dcc688904c8aa9f7ea39cfd3bbaa5a51a62bdcc2407fe237b326278ee3e42802b2e350f8120f9f7307b249a920aaf9bb0fa357e8bff1c046b3d0445bd89b78cbfac89fc54acad7591a775c402d794b47f79844a730136044b1202d5f8d4b0ea15277506806742147930158b681932d47f94044a040d045d77b5b218bfdc5124eddf352bd3915becf1d9f677e5f83a4a8521d6b67213894602ee9304275cbd56b537e42ae9c0ce991bc2933269216b9b2f67f31a32457e530f89f6e8418bce4f48432072d6986e8caf8047c4018b43c509ad23eb98e44c3daea4c4d8ea8038a423f1dfe4e4a0a10713ef13afd908ac6cb3da0f436ee86b921e09303ab5756677658c24c87a205d5dde9b696b622bc16cc962a6205a8db92b0f2f5c04b70decbdbd424c43afafc7d85d4d1109255a15a7cd0317df81a3789c175d03c4d5dc93d3f656bef0d3874fe3e1cff9163215f921a2804deadaf10d067efe4b4e5e5ce643cfc1cdbea6e7b289b83dc5884758e098eb9350f369fb04021e5ca68dbcb552c97bb062c9e6eba22f765b4d8083876fb311921230b5b300ebe782346d4a578b61113c597f8b147f2e25ca8717f6fe813715834c06be07379b4bc4ee6ae04bd7798dd0d22f7c643a1a48b510fe29912ddb1a1d3c0d7a089d0308372603e688434e0db3868c08f2ef7ddaea80abcb318506051fb590c60c70026807b780976ef4d6cf05996efdc40de4dcb82146a36bc1cf6ee5025dae4a02f39df71600b570835a654472c2d7084766f63f48b50eb0ad13a5c541dd78904c7ad89dba946a8ab8825f495604e8a45412cef9d1566dd50b24ae2399
  | 4, 7, 0 => 0x24028027c0200400600c02a01400a010008020008010020040080100200a0140280700e01c038070120240480901602c0700e01c0400801202805c0d8220520a41703206e0e4268590e81ec3e89f1682ec6b0dd1c23e07e90d26a50e0100036de75d79d76181d6dd79d65d75c7dd6da71b75d82585a6d002f7d0ac2f9a45880cc0b278a4ed756bcc8898b8d5a96eaa65c368c86e5c14db5c856289a36d97b352c40eecbca10591df71588c9326dadc71f05a477099cf860c7ba5b8b02a9eb5220b7ccc5d01aaf45060d2f98e9ce3156a95edb899a120041c46488da0d353df35e8dc0e1dd36440d3c85c64acf2ef61ae8d2991154aa608d6bec78eae674054c65b05a0f7db4e16e0b18e25da94ecece701f91039f28d9d51b2520f334f3bb9c53dd4eb6b475b4ce8087bef1f4ade76b4609ccfddfafe870443445167f4edeab701d3b41da3c26ae573c9880b6465f8686d93553ce4d66202218284229349037d8bfbf325dd3434934a2df1c89341fd7658d2f06e02aabfe210f9d102fc4c306fa5f4292b3167391773165c0a03665062578052f873cfa591b4dd1289f09f071a93fe6144e3de027b6e398081b23f9e08c635dc3c08681d805561fa9063d4dd0c004af92c5f2ade0f7e828b66d395d1b02d1d32937fbba9f464770daea12607a673d1942b6660b7c600da7f16fafa0514876392842760e7cb02a51be0305c554ab14c5db89114f6554158c670441bce5a28e000a2e6acff595eeb3d6bd5018cbf801acc0f21027b15a585f843af314f22c4df48bd1bc6a09489dc81f7fdb76cfebcf33f8e8e997f9d2a981ee57e0f9f9ca4503a84899357fe83b3ed3fad5e377a5d42af769b0bf89863e8bcaf5fb962fd89c95eeed3ad0e418b145e62e313fa46d2713648d8ac7da841fd260fa8a13784959aacd5712f0fa7500bbfc35206163eb52cb84317b20d4fdeffb8934422ccf61271a40f3bb56947ed6045af5d8ff11e71915cdde51aa2b4073b233944cc7bf3f0dfa84c71e1882e48e7045b9d672918200e894a6ceb1f0483ef1f6195ff39eb8b6c1182d65157b2ab91399878853b1270337460ec3c686bd32630d7fca5988a7d3e7e7cf95df49480daea6709b6f76fc1ef36d8e8330b98df3f0fcdf3e1bdaa6ab4fb732b0165cfcffa394a304cf538d5213a87a56df37869ca1d2837975f86536ef8d00ccbdddbfb0462ed5f1df3bdae48ebaeb9b6b61d90b890bbfc9b53a7ad20bb2bb12c327f1cef3473cf026199a56d626d6d3f4fc8f09bd4b12d49234ec3a603fa27754d5373843ab31cf337d93f3762cd41b257be2df191279c403e15cdd804b103aaeb9c445a9e386d3dcdae999e92cfc98c4af282f21c764d058eeb139241ba7d0289fe25712c450021932d5cd8262b7dee7c58bc2fc609d60800ca2d3ad470812a0606cdca896e2914bada
  | 4, 7, 1 => 0x1a418410408807402001006c0340101e017010802801c1f00880980001e81100d005002402c0080580381f01481f41ec1e02c01841e00e02201202e0
  | 4, 6, 0 => 0x7403001700a204c012004802c00d005c02601700004a81e403b008806800a00207883c418405002900bc0201700a004f41f009802a02402d20f2030000c1e0036000040018806801a83c003800402a00c00e600004005401400400100180180300600c0180300600c0180300600c0180600c0180300600c01804809012024048090120300600c01803c078120280500a01402e05c0b81a0340680d01d03a0741002304c0b01b840092154348c68b802115be35636ab74692645eb5358f77f9487b9dcc5b0eb0648a9f544047262418c7a956dc86e93fb733ad6ac1ce409b026b4a26569ed6b78ba320f15ed627359b11f15d0b991ece46d8298c0549055fd6dc5f036e2f9aba43c716433f5604551da55462e2ca1a046f1f0d92c2f9ca3c609321b36ac3d3cf4804b63df7039a0838d3b97c502ce0f4e3f9dce0be8c02b45b27e44169140f01335c8232f00101e72a6d4c1cd06cbd8de105e7fd75e0d9c66ebe38d1f33a0d3b6f6a8885217061a3500c59201f1cb34e4300dcd80f6b32597422cc5593081a934a62d5a406fb251303e5793bb61017932c0af49be122d6ea021ea0942a1de8ffefdcf3da114398f707b9ce8544993fcc085f33178088dad5243066d19410aef5bf525863e69c06c0554e153a028cb2adda9d8c072afdfb9b4f1b2d8d357316b10349b1909114420e8d3469ac5d67d3d81446ad75cdd51ab0b21a3e66c5ad9bcdf00f1be102323b07a0d23e43c533c5f5e1daf68d4742111ceb8d5245a008e2f4793d1b538bcc20fa403385499a06aeeb24ed534465583f639e6776c1236203f487
  | 4, 5, 0 => 0x1641e02c0b00432e589abdd601ad7701ad7701ad774c8b4e
  | 5, 10, 0 => 0x200801000010000
  | 5, 9, 0 => 0xb01c0681401400028020c8080d0280c0240a82608c200b8200001e03c0780f01e03c0f01e05a0f025c4b8b51a64b4b498834c7114bbe206f6698bc08e6e97956417d4ec61fb5252134b8cdbdef070686165e4ed023b0d86215b53e31307c0a37da268999815d84002458a560427131e
  | 5, 8, 0 => 0x884c87e0b19f60af37f014b9c5e379c4ac83eebb344c4dc4d73209bab1101a0ba2c18daa19ed0bba754ba7b5c848c720c3aa2431d1e27ce0d8c67d8f4a6cc52c00074b90943ac102ab7fd85e06f0f078d93b491e31ee87e5622c89ef43b75b92455f74159d1e4f7265b994562a6656cdff6d73e3ed9191a042d2b4ea3aad65fc96a3e8b2b9dac7f942946e2be4a1799f75708fee682216ad8fb1d1a82f20482396046495304aaa34cfafdbde9d289a4398956c4abdfe4f40156ace970f3d553df64211351d5331a588c7f93d9db4eafddd2d49081b9743ecf327ef3dc0a7f8de97012211dac51b08c1a42bb7534c1da1c4045183a5ee18b43de0476e001e484effe11392fe786e071a0f0fb25b046f0fbb04c309f7f55394825a96c2725357dee3cf5a3e6c9814017e2bd89780272d6a4b70f6868135be067697bf4770f3f4fcb9f2d8e580cc1b6311534c0ae34cb023d6cdcd74f2cc11263f197fd07ff3d8144f0b6f227b9303190db56fee6eec4453be667ae52ac1701758fe022c59d12eea5bd8a0bbd8c8d5764fad3ba74ac457756870293a2680ebdc65801e104783523cdea9feeee0aca0645c873154a6ce352686275080b0e51594430ead9ae0f4b0a75f52b405a20b8f9c71bb1879a8648bac64778400cc85d2ee905ad910175f01b5e01268a65562172ebd179e6a8706e8fe73ff8ee61b2f7b1cc2132d4143d7ba0ddf9fb5211f9be7fdf39f88af95aee531912c021581b8f7c640a2334fa3d237df7fda08ec00296aaf768b14b884d2a02a25eed52397a82a9ccb68de2d542528092096adbae0c566fb3578222c52d01ae83156a63164651501d898fa04851d5a770c8f53b8445fcb72d278063de298bb125f99f2448cf6fd891c148a593dcae9975c1301b8d14f00c783c0addabd80345866baa6b6b90c258154a45a3af419b41d03eec48edc751018a7a8b9d7a94d2b3629baeb8620b179995c92c717a232b76f5fb576757bccc49a7e48b35dba16367be5c5f21da0964952f06d8687d0df2f0b92f06cf5443e412cb0a7feb067843a1f173451e8943ef58b739360397404602b51b2862dcd0e583fddff483273855854af1927491df9d60f5b9db1ad449868105a114598193e6f08ba7a0f2deb0cddb84660392cdc74c6dbbc9092af39ad7c0aaa5b1fac81e228c01398f2fc43778b561d2acec7d54a351fd538fb2fc6a5f481c00f7ec725abb8837ec1b98d9b3a6a5435a8c5fb9f4e3ecf1b324644929a4d5ba0856bbb1978cc037a8c6ab5a8b7a77eca7641ed0029edcd58ed3341cd7beece1dfa39d81113326564654ab4513db780383124624a44c8039f20bed03789135cf5181d72eba2eec1fa4f613abe9c53f83f6b6dfda4a8256b1d03d4fa825b7d40539d9b9a43b584700261634771487b4ca324e847ebd5c425ebcbdaae0012210
  | 5, 8, 1 => 0x106c078050280c600403005006108000240780100c0500701502c02c0c81a0200200600300e04c0100002f0400681201484002804022008010020080200400a01c0640e8210560c41983c0801082404c0a41602d05a0be1843188215e2bc5d8d41c03a88390925c624c5a06900001637a18a191e7a28e292582085f7de7e39637e18e686471fdd7f4117631ca9d335c800b4ce17bab9dc9eeb9b7cd58af3863ce769cdea1861c88be033276dca031ed63b08dd1d683d0c8528d0809f8991d365011674ee7a2e9431c6031d0a973835f7ed1507ae305d0b8ccb425ba4f06094ffee21ac789f86238c2a79d78b19bbb913
  | 5, 7, 0 => 0x9a5ee680ba81a9685a3464b8bb70de77ec93e7044599fa67004834fe03a19ddc3415d15744ed452e928b1811cd29232777edd8bf3e190cd4f0d7f122456c96038f8b7b0dc87114ce5f73d2307d0e0219395d4dd3bc818a82443c3938c296236495c60fc2396da7baab985c50652ab36910f5e002b75024b1a4e4638ac2af6e8dcbd43edf15da13ad2f487886c3fadd7db5d10738f6f4a65f2ad334012fbf8c60112488b6f5bbdc5ea56b638069b55c5b899f82e71423c1014ef7a88a4fb18e039ed8825d47c58e5d7a5ca2906f026a783639bf7c705ef413232c0331cf01af7256898d6a07644553923bff3fb23bc0ed4fb68edd4819587d3067c90533cabc7bc3b08b473a1a511a4537b5bae72c1e8efea5308c6ffeb94ecf9304aa83366b491a8a3c9e7d80bb72311e1effa15e8fb6a3960efd8b250326e29bbb9da87dc616fe444a8b0dac67f3e848a5421bb45de62a1bdfbc232c7444346717ccecc45f311554616ed5fcf6a81f9351eaa0b2064444feeb65e03705c230ed8993ef1fa9a1e0aa3c7b4d8d582a323756a097481a2f125ba18aa60bec8d87e4f298f0a6151d0bf363a166b4a2725a854bcb9d7e58472061a2e3b41432acd406e6c4c7a2721d028ad92772b06032d6be3bcf875d56a31fbab01b5c3202aa9b1dec42998b03e4f5eae7be6e36e03ba763d9a5e5682cfcc560f33dbf793f97830015b048f9301cec494acbf269fa6e04bea2aeeed5a22d3a2eaf25f2c98cd3b7728b3c53ef56af38f92fe9182b2df34553d1b6c2546e92c5aaf3d268590fe9f7cd212199a05fd25470b56d2cc1aa200c63c8696806aeaff2f7c3cf398331468f3d25af35fb839e415045b8e314a474ea3c337a18ed341acc5c0133fb2c48e94223539c3057be1f2563086dc508dd3a10a65a1fd6357c8d8767b9742ed8f5b452363f922ecf13b8013735611b072c08a557b67101705091212f5bd2537bfb44aea275eb282cfada0ad8f6fcc6204ccf75ab59181f95082927e9a3c460e81a8ce5daaccf14523deb1e5f5d3110702378097aaa773620f5049b8d340e98795a51a150c883a7fdde54512d8f78bc32b11ca20e7bbc4a0653dabe65dff339788df4007f9d8398c4384e1798265722d2cccba741f1fd96093d4f641326d2551035c321f555b4025e3d6f9feea186e0f9dfee03d08978a201d40202c2c8deba3015a67849981d391c5f49892cb15035550e1a46489e449ea002cb593a765e786235e1e59ab02d5a468ef407fffea1222c2b1e7a5372278c9a21aa8cf6bc04715356ae7a11feb15d415441396be984d03f60e1db239ac68bc1bad654c536ae737ecfb34589014d62b5d014dfd3c74358c406e10392ca8ddf23c18914b356e44d14d918b4956a056b7b181701ba472db2a86187e23c7e8270dbb60483e4545f7360df1233d6650fbb0d129e
  | 5, 7, 1 => 0x206a03903201300a05a04300205403e00800900405201c02500401c0140000800a800100e0800780d308400e0000580600ca0080a00700320050820800b00bc081080048018098068090038040010050020088028020040080100200600c0180500c018030060100200500a01602c0580d0260540b01d03c080110220460941402a05c0c81983d08210c288550b21783b07912a2584d8a31702f4661082464b0a4c5244e00027de82185c76176269f72296186195f89c75e85e76181b7638187dd9a38df3e6e0850d1cb10e3e4946c43bb726e66d3febc9626aaa01e6a9168201b458fda705dc98a012d2ca266cfae365677cf7f0a1f004b12206f893c16998dd1483b5ffc27ad43271037c8f5b1cd2a5a54722d0d6493f710aded8e2c151097b5c2f8def51f7fe7444ddc33019ab735c92c0169c04f5f6231ccfdc95c5e5a416d776a8e9cfa0e575979d00c8b19f03801359f50ae9c1ee36c186acf7c12f07602deaccfa34572b34e78af4dfb482c7dc70648f20679dcb5899aaa07a53836a15f334a810d346d0c0f3f053295ab80480a3642018697c182d5042a0f8bc43e555d057ddd7ed906871b60858cbfbb1219d5519754986eec2624b472dff3538cedaff856cfd99e7a093c6c90169e2b9f0efb5000e920e9c73cf91aabf7c5e137798d0bd9941e83ab5e76d991324d1ef1e722ec8e2ab253e3a9e2ce78dbc176bb6fd86b0889892d255e3102bc2f7c183b2603e6020a5abeb73ad73fa328074361195184c5505bd3115cb44dcf61
  | 5, 6, 0 => 0x1a00c904201e00f806a03601900b205b02100541020600320130058013807800e00200005382080c005a01f421007201c805402801200800601440a000284140000e808084200600a300804b001810908200002200dc00805d80200640180580260096002028007401300002280000400380140040080100200400801002004008010020040140280500a0140280500a0140280700e01c038070140280500a0140280500a0180300600f01e0440a0140280580c01b0360740e81d04008010022044094128270580b8170330660cc1c03b08e198380811036800177496b9195e2fd42359c692946718eed5de94618fd90139a2bee39957658cf9ba40e5c9c0dcb234c22fbe0a81e3ef9055ec9afa021095fcf32d666192c4f3c4dc44a7042d8196587d862a089d758c6ba3c4d301244bde30f5b47ae349d18b680c5fff588bbe56c804b2f683fd51e36b4efb038f33baf8f92b4920416702a204d9ee0673118f1438197b7ca7c2a84d7e566411a9f39eef46c3c84cdf79f8e34e0a89b5a412660b18d380bde4de3d4542023862725e7f67675d5f4eb3d5824a0b0e368eaf41081993734f2f2f839b9b276a43cf6748e188b286cde70b7c7f37d60afd1adf8607c02d3e890127f93bdf81ce2973056d38d7bccf25665550ab981ea4144562ee03b7d9c259e8786c4501d3fca8a20f9de5adca14b205fe7008b8f6a4594f8a1db309d733c3a718f6fd8b71baf4c6eb7608cc026072ac219841524b3500ecb447aca930aede0f4e53b82711cc328ddff43a255790bda07f6a8d6915d61168b1cc2a08e36ca532052a0eb028c91b40e33be2a1fde8f79cfaa9aac63cf7885cb17b190ba4e176664b6b1c4c80de2c57d602c680f2e50802dc78acda8b6b52182219165976ab14867bfd70116afce3f54312c1599d4740a9961920fb891bed83a28e692f8ae7f3b69a025bc91b6fbd947642d49724be118b3302ef8cec494e8d17193a4093bc2f474272692303b62efe78f3f62734b9df351c8d99aeab550365033e1e0c57a96b01275d191832bdde93a17b3e356b442b8a562e2a6636a74ed96ad32a74364769b2663f5595706d509b8b56bb002afb7692ac4e2bc146d4721d4896193e06d56036952eb60bbaff2cdda0c915f46796c3e7e4b38d5e1275e24af793bcac1df86adc54ad0faa2a
  | 5, 5, 0 => 0x8050026004800a001f003400c802003f02000470014001800001004012024048090120240480d0220440881103c08c52854c93494ec37b25cc26f0162f6c43301638350331522052ae9b403b308f86032c6726667a0220408d10045f429ff5f015dbb45ae9d6d2ad7f2ad636afde904246ce04ea1434d69ded101a22ec86d0202f2a96aa1d309eb61
  | 6, 10, 0 => 0x200801000010000
  | 6, 9, 0 => 0xc03c01000170480d840130441480010020070521482905219a3d88f97133470cf621451eae1eb995e32caba4bd8824f5c4a657e00b57553520149135015123fd7d60884032f06773b405e83106ae4e
  | 6, 8, 0 => 0x2018008000c207c210200481501c05c000160168220380a00a013000030040400a00602404e0800c0108400380f0220340300600c0440881702e070110220500a0170390a0198360770ee20c448891282ac558b61bc3788e12225c5c8be98e3602a091f8637e292082165b4ee5044fc62d163571ff85e9391fd0bfdd7b6a6ad982f2a3e3cda7708a6472f3f9be2982190ec413dc431720c5a5aa59886da8fe9c78c5180cec9facf24068f641e2bca428166480bb082ba78911d7f80fee917fc3ef26a0a36c59da093def991d8a77b04a33dc2e225254af7e0416e007fab5f5cca5b9d417e92e863ddc418c6b5e0b749059de0ce3f86ab8be5108be02ae07db14f84d0f8015f5a32235454d5a8a5d04bdbfa05300a5ccd7d4a7c692af376a41e4961f17d5e91fcce56a2094dff767ad98d6f0be12ac43f148f5fa9c056e6eccd6de5098b3ebe06f0f675166cc3d0e275ef27cc0ddafc07876878fdd226b89845b11fd9673fe2040c74257ed165590d0a710146fab09751642a5ca5a55b597ee2c13b0efb3832173995f0ed43129dd2186bfae0abed3744310114e36149e9ed4b062b24bcfee625e48b75769a8ade3224675705835749dfb3768aec43c35e41811786038bd9ebd613bbcd3fed7f3be1f878e4b8f757867c856fc2402dba4d3f5d5c871896ce2daea4e2c0d9a6da4e0cf8e962bd0f69a20024fb5d19fa859d7327535909b83c
  | 6, 7, 0 => 0x1761001020a807206802e0040880340100ec07a07407806a08208008207a1000b01481041000700621000200900501200f00c00400300d00a013c100110220440881102204408811044088110320640c81903208610c218430a8150328650ca194328760ec2184b8a81502a0540a81722e4648da1f86de8e0723bf37849d2a93fd6821503f8b42183fb33eb6655cba72b94b3632a23da15653ae53d0df71b1c16096056decf367692747faed990d705dcdc8e270e0196a7fc9341057edf312cd03b183d56e012d04040cbc1dafbccc3bf670d2abe7164d3ccf0385b4de3a6133a430255faf210c156d3f68e7757471d3a24a8df1773bf99fbdda97e1d4a669c4e
  | 6, 6, 0 => 0x4d4200160097040668cd334999332290236cb49
  | 7, 10, 0 => 0x2801000010000
  | 7, 9, 0 => 0x12028030000c038220682007801008160500807c0f81f03e0f85d1172aa64cd91b249cf85f0c0005b1ac074dc7f102ad997ca86fd0aa82e6c1401f16c7ff18f33dd18a698280741ac115921c94c60eb2b0
  | 7, 8, 0 => 0x803001000020008100740b81402001a0b41404404805808010056010160340301000e03c0200b01e0680d0220701582b05910c228450af19247ca594b2ae588b496d30e648d2a2386c001a071b81f81f89f7df7df71f722b8c6f2ae66cc4734b874077f0cde3c0cad73a08c548fb2e0ef5e785ec50d8ab256d7b8266aaca037769d2ae7041cc8e8311192db68987e8522cd41cd7cc8cb3f77f5a9cea92b348e39eee94655040fc627d36715295f52cec76655805bb94c93a5028a34bf480fb75f231d890fe51856191a0dbfebc4ca81a88e30a69782494678c7532ae1f3a3124c141d3dc9ced47c890943fd0c292dfd888f984257206653a5d0c5694d4b69be65ef0c3f2368b535624cada0bbb169d775d5a524bdcb7d08696478ae3aa5a7692ed3f7b9562ea623ca848fcedaa60af7723f25653e903e5e8fb3b9b588d092144a545d42d0504f812a92c40a683acec9031181284146a4ac58f79499f1fe3731602dc2b3287e9ecc820a28290c0f8d7e2016790f07af7676eb963e4369253d5414e3230004b8335cd417da08dcf6f2816309743bad99e6d084dd2ec015a6070e46a8095ed6761c6e523cb7d2e6199e103705a0b8a512f3ea7fb9391c8fa37b405630144e523747aa771f8ccfaae64cc490997205a3a5ede74749377be2236937c559e6c069b03acafa7c659b4fb109b7def27b38b90a735dc1edcdcb46ecddbc8af081dca4cf92cafd1862b6a4a282062959acfee7766309296da5a11314f9a34d99320624e06aadd704cbcdfc1e87b771e3ce1788740a93ab0a99fc8b44365300197333aad72e6d5138a230fec6382d7e8ff4f15e0dbcd7d37d0ea8e0216cbcc43c1e3082eb1f0948d4228ff87227c9527305c0177db413c838bebe77de053e569597a6c0daf8914f21081175a6260d1d9852f8bee7c9971d4add841ca8d2
  | 7, 7, 0 => 0x1881340081681501240680540380080c80a40001cc0981640981500d00b017014005417414416c17808c1401041402201a016013008808008015c0202000a00c00601e00e01002004012024048090120240480d01a0340901203606c0f81f03e0b01602c06a11c258590b21742e86a0f02244b89b148290588b618631c7792d2a2684db8e8a28678677df7a289f920b5c2d02f64b7addab156df407eeb24f594b413b85c300d22f64c8fc59515aa4e892bd1dbd5c5562f94d4ea7c996f3872cc197323a126272b9de3975c01e475486a95df34a388ad9b79cad228fd15d8182d0d298f2e3a012903d8ae2fbf732967f2b5fe10897710ab879991edcdcf9142480cd6ddad42fb07ec18015a0f4c4a0b3adef5ec847e1eb366f637cf6e124ee31802e69cae67a8705b6331fb241133f9fcbe56e970d802bc73c91b7737502c024ebdc0382c8431b3499eae41fd4a6ad90c30cf8cb3378cd2efeb320abb1f6e6ea9f41bff6af9c312001abc6c1819298c6260ae5cc2505c90c702ca78eb1dce9097c8501c0131b226118400514868ae33b4d3276985bfea0bc23e3ecefddc10d1f57be9725ff80229be2c96e07b1af8e24619b0d5ecd23d8a04daa095482fe31ba9f1e296df34b5fd01f0545c96038f2b586a4d8c703cb2b754dcc12a7e1d40991279aa731538ee442c02664319d335b1300120e93c280b5e8c0bbd421b2196f461ae2566a1b0e2f74423159c622a04528458893fa2bb2856a35acc521e7a4dd26f220c3d9ea1f5d72d3b51c07a9c6f00aeb537020bbae6bc7dc51f87eff7dec0d2efb54391b537efa3f4060ede7309a7434f8185b0cf46b5338b7eafccde94419cd44f5e12100ec3ceee7b70a5eb6a6969f99db23e5b7f9a03c7a798012867fc8dd08526e7f16fc950550ad38276c571da2ed97dc73c313f2a8c7b4db5e63c6d28d8
  | 7, 6, 0 => 0x505f029414809b021011c0260bb0518280110068023010c08c00905401400580b105802c414806101f805000600c050028012805000001800a00dd008041008004c02001c01e00300c0180300600c0180300c0180300600c0180300600c024048090180300600c0180300600c01803c0780f01e0480a8150300600d81e0420901504b89d2995835ac84a300268b36e2761db2c94120e61c99e5b5c548fcabe6374775f4916f52b80dd5e6f829118685d3d556c64dfeed88ec81d62e56e6cc5bccda6700aa5f95c530f1b02b122aca97aa5ebecbcad6787b9cd61efbdb820e19cb00f4a7bae13778ff94dd03f773b9203ddd8e28d69d81e46ca602c2115cd047eed523733235ad1d0be2bdccdcf869bd5dd014e0f00cd63492d7979dad96d69117f5ad51dd60a9fd5ba96c5e097f4c8bc45176e915c5bd38dba487f763c6af210ab514c4232fbe1e1d28506c5590962a4
  | 7, 5, 0 => 0x4c14400001e0600c03023a0c50780f34e9bf4140
  | 8, 10, 0 => 0x688400801000010000
  | 8, 9, 0 => 0x12014000202a0582608000078240741a06c020182704e09c2787613c3147613b3146c4eca0049eb16001b4de0391d1e65bae2a2b798067df04ced6e9815896f76c1677d62839d6c0986d35dbdb8ffb19a405
  | 8, 8, 0 => 0x3105c014038020020002a004088050018340420302804c0300d81a83403812021804050028060240780301601007004008010020080180500c0180380a018048090130280580d01c03e0811523546c8d91fa3f48493126a574cb1d648c7a08e07df92385d7a081b864f86c8fa40deb6fceae499cf34aacd1a8e3c6e9d061de887c814e91180b4f053a71e845cee9cfd569b265b7f9d9de66fc226962e711474426029b5869e9494418c210d681df5b9b9151ff81adf7830fc466f5c327031a60ff37931feaf1d4c13309bcb66acf66860197c0140baddf11c3d1740d43f09c7e52637b46ec95935c890f2e33056bfec7f0b30422f658f60ed552873a36ffb1c45db9ffc07447e790a87db8139e946c60930cbbaf1736d7758cbd7cff9e07dfc18338a1dd9ab4b2767835c0b83ecbc737802f54ab155ba439604e2c0d4838e30478822121b098f7678a6fdc037a226a4b34bd2a75bfbf41c3ba1329f96c89292f34e87a2e02432a07551970a9d6763f0f77451ee029a26c338ece2c48a10a2c1d183e43232127213f25f45bfef2942cd5306a1a0ffaf56e07a023b580ff6fca3243c141d22768c638abf543f04917d3c9edf2887032ab1aeba90f6ea1c00fffa2ad7965b85722bc8e1447e2381588d5c805e51c1f4cd8b91bb78658bedec0adbe53e5aaba9caf22cf8b0fa3a4b5e3153539d2da9e83123e221f8e0118a391a2c559ef4c6f9d8d31c493a7a7f37586d014f0256a16ec147a05883b660f14c11b794db098be87a7bfc883ab6e9a8bb17e33fb447a4252dd479030f70ecc4cab9cb15f9544442a7f13353ba36ef0b72af76a00ad7286edae975e9b8bed5be7a527f8c202221a46618caa37855aa75c2ad24f95042e732cc58bfdd097912b28d515785794845eb7f1a3c462d366835f3d8d244b47cc6bf4f9a645017216
  | 8, 7, 0 => 0xd40a20101180b808404c01601015809603c00400200e0d802a00407a0d80480d40da03c0d01301420360d20d80301000c403008e01c0300300500a01200f00200600b00900400700e00a0140280a0140280500a0140380700e01c0380701302604c0c01d03a088110220560c01a8350740fc2404d09a1483a0790fc2084b0a415c2b85e0f62144608e9223221e38a47627a182085f822760f56d0cb373b059a788b7dac69b20122e8a047e5fcbe1b94c70f46e0c4dc9d5a76501d31c5009930787a4c9409adf8398f493670059a89d58aac727c65a7cddaf389a5ae04fe314d6ab53f4d3dce3e4e250fb3e913ed1f2b96d865d13eb915be14fd8ed799384fc0b555171eb965053108f6273344c577420304b49938a01a7fabd48e4c1ab7dd08643291f8f0113212ec3a4b1177ea2f3cac30136c27465854ae0de4ce8b0a8b670ca9c04559755dcfb20ca9cc781d9deb24994600ee477d3feee878b6325ac2c9871307e2c3b66f68bd29ed2624e5936f49e1309af5f526fa359984cd9ea05f92c266106cdb788c96b11f900769ca768acc3cf6a2b948718fa5aabfea872e2195d1a6fe05a86693573faa1cfe8ef69bf179ecf62b9cb9655cdf89e4442302eed3293618e11f5996c09adee1e51bd960d9990c40ceb4b80367bf7de5d1c3b54a36dc9f890c495e404c1a1ca302d58384db73dec923139df63134a323111073127b0db4e7d501f167864f0c15847f2dcdbc2d83ac2ed71e64e7184ddaa6edf337a84a0addb2bbdb0cd50576298e306d0cf4b7de65a52abda1587704dfb0f3ff01918af1878e2176852d67cb6f08cdd4682f536334f2479f7bf772fa34cf01c4a7d45e3a64e6c53726d0dc2abc6b56095536fd
  | 8, 6, 0 => 0x160d206c029014005401900f005e01e00b804c03400300000002980d606983401e807003600e807203001f00340120000800218060020098010024007005802401c0240480901202404809012024048090120240480902604c098130380700e01c0380700e01c0380701302604c09817839084108260680e4bfdeedb529350704093ee9ac100cb7f2c6e6ae9d16a82a7beaf8ac80f2a36550016d2f4bf10ec7c26165eaaea477cd7a4106f635346102cbec0360153227fc3cf76028d5838e672306cb4360bb343781edb8a0652a58fd1a3997364effc65b605c0d2911c5fb9590e8814b3636501d6a55106cf
  | 8, 5, 0 => 0x401c1b0152352025e5e
  | 9, 10, 0 => 0xf0801000010000
  | 9, 9, 0 => 0xb81a0281c05812010220b4000c008008000802a0a0250781e0181c0380701c8390720e42a8720e42384708e200470aa9722e45c955be41ad769d307564ead04cd2ce497f14c3c1fa6fc88bbb176887290973bb5bc2720190115725b94a79616aea2e14859c62da97c2fb7318869f0a2eb3a0567bd
  | 9, 8, 0 => 0x7498803cbffd7438788284b9f3e68830858f8483eec43188e813949f5a6e612bae6321fadf56c018cfd37e4c030b57028ed342c9095f55981db6b5524b071334dacf7badc03254e6efe7374e143467e5018205a3330976eb2e9773a5d99d99ed277f1a6234f94feddbd85c7f0d28b43e0bad45a8d3329ec4f84ad348078df402a2717dec9ccc5b800c9279ed728b400939bcb72700c8d6ceb98d5609c669b590a71101cb77ad53ff1f9d97670b4487e50e374f4c2ba8168f56d5eab9141a017da46f1e391fd1cc5f5c9c7c113af0bd3fc849bf666e6953f446189417ac1c2d2fbc0d00da1d334d5c775cb29218a50f4db1e5138780f91b3810fc00e06035679cbe3bfb41fb936888149d92d707526d00ca8e4087e3227d41db3aa0e2c24c0f99a094827e85799b473a1f16e66d682d7dea5b1f1c7d5100a41536231015fb838ec1e361130ff8e89b3a6ea9f0892f79bac70e534c6ea12c39bd234964bf3b2001de801b918ebcb8e0d4f4742f0437dac1f8eef1d719398211da10d1f3db60aca19f770181468171c30242e8cfdea426ff32c5bc76b0366723fd487cdb6e04647add0f930ab458b1245ec4df049f860b9163e33f89db9a645f5530a78455b137931e4b94765c781efc8ee34daaea15141b87a98fd26663709a33d814d0693addef23c086e8c24cab9fdcb0540ef8be506b11293b40c270565aa60a24d7178cd1d77d77405e8fefdd1fa9fb127f275938eabb4caa20c86ff98d09fdf7940541141bfeb4e11a96c40216b5c6b345e53a2cb8659ed8c4dfd335fe849abe3dcb1eedadc67f7b8213846b8e071d13711c56c2afea9eda35cd12309b4f6fe659b3df0b246ac637350ab3f0c434830a45c52bda67e017afa3d3297df223a3f070e85606909bdc389ed6262b263ed78bda2aae1de06ce39970655150b7c676d762cabb56e693a970be6d03007d566c2717277d6a04b22236863a44b5e6b7f1ab3844143096554f05c03cd4b70426ea46e2296c070291589d22fb26952c45fcb76339eed28a59c90a337cf6a9d0c1ff46fae7fa7acc6bb1162609378430de1462ca0d54e8609282b26949d08844a613c926778e191eb3e08bbf79dafae9998969e8ab02ce0c75ca428b4510de3a85574d286c0b041b716553c856ef9b1f30676d2c3a973505f401e6cd034b64fb04ee01e6a9bc6c40655cc3b0c202c6e8588670e8e714fa841d159087fdfc549f12f8acdf8cd2f8048a5ec6a16fe83afe6ffa4d9c4939634d9fb3042032102ebd020459e6ee103d1b145893c6e514c57c0158fed29a99eec359b34990760148ed6a4e3060c0f866686e10ae79dfe5c465dc3a94af80b8c87e8c729be87131338054b4ab619d01e3860c6f86e391f39915090ee74b3abd7258dde0fa09d10c0394c3227af041f56f60351615d901079404e906286ad804da01
  | 9, 8, 1 => 0x206c0880a805024018088000980701983e0000140603b0000a00a0000880801e0180b81802d00c058090040360781502804907810006010010020040080380701c0480a01703a0901302d05e0c81a038082118268580be17c3a87e0fc288668d91b63bc7d11325c500a81672fe6ea60000e82789f8a29248a28218a68e29648e38e38648a18e3eee6f8004698abfeb4603685cd70010834338ab54eb773476a64cb9e9ad8a9520dc35aa8163563057e66f12bccef
  | 9, 7, 0 => 0x8f10ad4e27344cecd5cb8e70455e2e053ac57e87ea8a9f45d8ef40a55efade8058c27d8dcd22f9539aa36267861c9057b3fb475d472de95fe7ac35aeaca637d5242186abd737d6142919a000e400f239118de55e13ac21d0e7fb7c1af7d619b8211c80f0331586205309fc6fa961053d34cee8665ddf09c7cb9248418e6caac2de49a6ce4a96a4b9204d01d691f4cba3ae6d12ab1f3b70902b66bba60faf6fcde1da99c0d16f48d735a090d41d014a0c9e181193bb2426e706de4e9e7b1a532e3f42a87db23bc9f9d35ed3dc27a13762667c5709ce8e2365955ccc12b99ed1b22cac6cec47168d6740c9dc62234697c0ea132ecf5abf28c6e516728a1243c0e427444fd340095f29974320613ff21b6e8f74b1ab402f2e320115f12ba90f860375835583541994f16c848decda50a416b4aa39fd65274c03852dc7453eb878b43b6b3830807267ea48f4973fedd5fc485c1603bf11c10784feabb533ad02d2369587e91d5c5c49b4012ba13791dd8f6c8c80bc9138fbde271bcf1b77acb8f7e0296e2fa07d1523251fbd2594477a4283ad0bba946197526205da04c2fe991f800d2d2c272ff079c2a985a4ecd82848778ed8fc4d25aa89174d036c1bea0b6a31e01909a2be3ddaf2ca09213de70b094815115debb32ecb8aca96b630400595bec75ab18d7854011b8c3e6727794f9d4219c181e4ae8177f46856e85d0dda01b706d7f577f799e8c881763e9273cef47ce46b8c4a4c5d2502d5f673c8e5bae53afd7cf637c543e09698e26d0f244d7ed4ef9865d3dbb82cdbabc8e97b59258ddd16c311388864441b8005a123da7a2006f67bea1d7014c8680f0d0393f6386e943e1388b4b98c48ee72463c56b113fb4c4e6135ba48fdbe4f1e511c33d97b7e3b6cbd8b552cdcf51f5da26cee16de317ee06ab4dcf7dd25cac6045cd16e9737ee6069bffe4bdcbbabf2a0f70a51d24f2c17320125d0851a67ab3f5a10ed11cb80ffb5ed76513d16f83da17ea28a9fb1a09d161f3c5f69e9812551f441e830f70b648b42bb67fd17a12d8e65be95f791d577a6791d09bc4f1678ba5add4358045141f304eb3376d93314d24bff3ba1a20ef1f31a3c701fe829b79698c5b7f9aa37ae8edf520027f6116d7ca26fbbf677f2e6e09238ed73dc6d03b8fb827aeb72743199dadb5dd1618c831ea94bd8575101388e1e3caa5f8bfce4d9f659ba9a18a22936cfce7502e4bf7753954c36846cc904afd8cb6a8761a05f1369d40a1a6535b23fbddbdea762eae6331682094e9cbe9466818403d410f4bbc39212f4a459520a13f791766e55a6856ca5f539915467af449cddf1c6a90206e98ab11fec5e4f2c8c11ee3969088a83c629ff12375aae0327c76fc552b3fcaff0014ef588882c2f65daebb791faf4ce227f85302d5df3a089b0e39760cb0f5eb4c9db1b0e2ff1
  | 9, 7, 1 => 0x101a81b01040c81040b802816405003001017407403c01012812c0280000181e01e80a80240700ac0040100480540001d41e408c1e02640201480900802200e00a81f80701f80001880602c03041f00602e00602a00402801a01002400c016008012020008010020040100200400a0140280500e01c038070120240480901202c0580b016038090120240540a81502e0640c81a038080110290540b81703106e0dc2404a098138278510a21702f06c0f4234488a816c2e05c0e22044409c49d488000a89c8207e785f9e38228238a08669a585e9617a08638e48e2860820c7f2e31989ada8c727eb02414a00b19c2ef4db7a38248150b3ed972665ffc86e46aa0ae6efcb66f401c7b4755ff6e118402d5d0616f523d2e9f7b09ee3aac4b4c806026da750044c6b3381e34572d352fea33513b26c5a236f38ec7540c73672a2543038b2587abf689123c8918c0b22b005d5ac49a11503976f3524faeede37afeda4087e6fb130c2f3305a109ed3ab09074a5b4b9b7c7d0888ac4761766b6978fd69b411527b003f025c1342fab08af166398ada46050b366939be44395c95c5b401738e34e0747a8c85f2aeedecdd87a742334245218a8c825a3053b23b7a081a77ac19758d25b94314ddd511ce6890e66f0761ecf226db68a1860442f1abf25068af010bbca4905980f02d1feb08fb1c68a9aa5631b475d815a1cbf2ccd78063ceb7f7f90f8da1b3ffd4bbf302f7608ac061
  | 9, 6, 0 => 0x30011807b83d41e20f007402e00e8078029013007203801880ac03401f00600040120f407a03481840b804201040980220148068000168048015807002900100002a60f207901840d403401b007400c0000b8051012007500803500c8023008001016a003000008002006e000030016003009001002000900400300600c0180300600c0180300600c0180300600c0180300600c0180300e01c0380700e01c0380700e01c038070140280500a0140280500d01a0340680d01a034068110220500a0140280500c0180300600c01b03606c1102805e0d81c843086134268510d01ca94000bed3b46509ceb084e0d9367432015322e6a81b6a3eab75617a4b30803b05a601d9392937ba88f17de8e314509f6a62c27506bb476d8a7d4813ce813a1bcabbeb80fbc6e0ce00fad65ed3fd8ac4251d793ceff1ff8893854d1f432f8d4bb80118a47ecf5148f6860277d4e5dc0ac100381a214c8cc40ac82da0b41064c62a826b5def629961880e7f47fa890681d3b29795feef1420f9cb647d8dd262c7010614706c472296a6de80c0909f42423e15c397615dd10b8dd5c5346722f29b8077ff6dc2e7e39e12f5346f5c57428a08e304a81829dcff01f4af58af492a9ea38498d7194367a78a4124cf1d895993dfbff280660215588801db1a59289364701ec4a08e094aab143e3bcf7fb18d2b46824414e4de8597fb9e6320761b4b04f881b8e19f8a0c50003b59422447aa7f984d19352a26488fbc09479903cf7a31382285e5a095428bea01d0cd0203ec6ef48d3ac8150b3438dbff0eff47c80537a9a9346106f6a9aa8e6338099e9405094483aab199aba08b4be0cbc0232ae921ffd8f94910b2e380bf457fff282765e16b279812625f2b1f05222305375d
  | 9, 5, 0 => 0xa0024008481eb07a41e8060817004200e603100c80114000060013401f800a002012001b402004240c0300600c0180300600c0180300600c018030060180300600c018048090120300be174976f6082c493e7153125bd0dae2a5ca8c87b68b02752bf3669b36cf08bda0a24fa459b0cb9386fc77d11a23e8603411bf734e02a7c3
  | 9, 4, 0 => 0x48181580167ce2d2780
  | 10, 10, 0 => 0x788400801000010000
  | 10, 9, 0 => 0x1a0005012058110400f83c00804148cd38670cf61ec3d885199b857aebf3cabe37da21c99b263d731023014bf842e2dcd2146c0e726dc4f91b5e3033069
  | 10, 8, 0 => 0x105a098070040c01380183d00a0000205e0780d02a0140180401883f0080201e0580580000e020050060240500481102000c01803006018030060180300f0210600c01983f08a1502b85d0f42184608f12429c6710120e4348c925296670d71c088c003de7e179f7e17a081f81c7e089c7df7a1858177b242e7032d4e67488eef8afc05ba7b42091a35267d946ce8d97da215b97a8e66d388500e156ef0e16ba2718bcc03df34942584052c3a2416ef0de4462c9094f308c5500adfd3b334204a27dc441a566d7ba1d01ad61962360616c3795a5dedf0168e4d26a0211fca82aef726bc842b817afdd8795b5d834f6675b77ddff26bfa571235bea5c8db258a7a0f6a574f0607851530306811231f8dcc03479f95d09a1020420d3b513a307cd082513c71d690f99d7e06ddb30338f8901cd6c874c992147de0d3220a341397125605b5c87c335ab055482f194089689fb779ef60da309db619e5ae00f2e5e92244886449dd4ce3e065fc1da87fa91ae9b9f50575f87bbf4c70d2c3fe407e65ca47af5eb4615be17b9d3ab9bf77c3289cc6496a0d33114e4822b60d01221288565ad3f0da00c930f91bbaaaef4ef2c5f47f12a8ae53230267a1c5f5f4908d93d029e4b5319bb2fd9098637b25527849dac1881398a1165de689c54844d40b12dc2c2b5b5d6986e63b90b5c8eff317c2cabfe8f6407ee4b94366416b046d1e10efe281e80191b828ec004b0cb380314970d013d5b0628676bd3087fde9bdb82dc395790c47445956e97eb872db33b477fd9f0177c3be1cef154939f1eddf296bafb8a9271f94d17c0c5d630d735ea5e0c2cec86697ed796cb5c200548bf7832352d9f39edb5224e764c2e444f3adeca6b3b8af6fd94ff4fc10d31715733d49581749f603687a401f9f1fe411ab1852846f0ddbc3f84d054938e9629ef490fded74f0605e6538c44fb2f57f0d1b4ca5c143542434dfebce37aa35387b2cb02eb557c449860c9ce2014a497eb57d811db2a996942cb5fc1579e177f0094466ebe1b01fc0bf2f455f74b32c09664bf8deb9e5612dd943b5e82132d66bafe2adfeade4558f51bf667027973a12025e481386291eaefd49860a1dc2dbd6f4849645a7d7beb832477002c19ade5c2601ed9ed4109dcb826cbcb3efdfcd55c396c8c77bdf9008f1c672eeed9be31c1f82003c4006e64c
  | 10, 7, 0 => 0x1320d80b408406405803c01801601401201e00c00a00400200000c0fa0f00e20b80980740920940740340f20f00fe0100d60f00c00500401600b01200700300a01401000800900600201100a0140280500a0140280500a0140280500a0140280500a0140580b01602c0580b020040080100340680d01a0400941503f0be1b84989e17a2f4640cd19a3c87b9012024ac3eeb37b5ffccef3c8b0bd0153b74a02e745420c8e7b26bfd322c3271ab7775267b42b41da4dd3a8862719e1892021f16b7ca475c47fa949905922faf883b149cd2e85e92aa00e2267db2ff773572e6e938877e883e1d4b0872a47abb3b009161e49db6571bef27f8938149bb10d8673e8fbc5373df243c7757086ebaaf8f504d236578eb7cb49fb9db01987970df4f5d85afc599ef21811403f6be396e1941424fd1c049cfc38f731acd4eefffa863254220510a65916d8f811e3eba63e677f27fd57419d7c00e2ed9fac81f8adab6e87c313701a23f8b64fb4713de82d9a9ebdb268c8939581b527246c7f28e1e7789b6f4078ab8191253586a1343a48680e122c8789bb6ab3764c1d5516a1594831e9a28b3ede3331897ac80afe7b4d3bbd9d7bcc48d9a3969ca791c78de1bcdd980b6d966793b1d6834ab512278b1329317b605766b023280cf17015fe8449cd8f8eaab1655bbdef9524b455f698a65b590e00f87bfe61f7f75601b
  | 10, 6, 0 => 0x1500a004281e00f0068028010005401800041e20b005900c0060023008044012e00307801c00c0440881102204408811022044088110420841082104208410832064108298530c67a9b5bb2eecbbe19b50719b99f531e16da69b6df438a02556c01e10dcf2fab53c8fa0bfe6a514ce4c8e738de13a7d02202d394
  | 10, 5, 0 => 0x503c01e60f08811066a59852b0644
  | 11, 9, 0 => 0x1a400801000010000
  | 11, 8, 0 => 0x380f0360302c0801c060140300a0100600000aa98e4e4aad8e31c6ab00200400801002004008001b381b34b463aa106b32556eafb3ae4248f911
  | 11, 7, 0 => 0xa80c8160180c0130160100f01c01100a00c060340080040602c0400300e01b00005c020081582b0560ac2a8550aa154558ab1562ac6a9002aa554aa9ab3aa754eaa00456a0155aab5aa4a71d8eaad1a73e4031ad0339af6c83c13a7a52023a74016850ae8e977bff77bb3f96e812f0ee47430663ffdf4233f1bcb27724b9302b6c406d1183fa5d08d373
  | 11, 6, 0 => 0x3f44098390720e41c8722394928894f603c017
  | 12, 9, 0 => 0x3000010000
  | 12, 8, 0 => 0x260a02008824078160700e0680c01803008120400a0100012c3207d15e32070a2547c9c1512d463ece1f3c00801002004002e54f6a4a1f4079fbc4ae7d330423bef4a3ff4c9898695769370115e3b638afa0e050a92909b58e02f57dc6165928553880b254b7ff210444410469e
  | 12, 7, 0 => 0x4c0780c014050082054000480240181100c08c0980400602c0001c02d0080d00c00c03809000017008080040500a01402809c1382704e0ec1d83b09e13c310620ec2284f0b11d84008014f29e53cb11d9400ac558ad964e2e28a46c2db5fbd107309bf5cd600686784ae02079588a15174eb2bf1d9891ce14ba965f874e522087c114fafa5cc58dd927ae556f11cfdbf1aa9babb0d39a52b7bf72566a44bfc4f542dd64674991fba4a61ac461d3ea0e0185f3f6d785f5c2da48eec8f71f78358f661fe043ef0ab1145920844884f9fd230091ea8066ad658bdf
  | 12, 6, 0 => 0x3402c02081801801400e00b80680400600000001c668cd19a334668cd19a334668cd19a3346699a6b6302db451990dbaff
  | 12, 5, 0 => 0xe55406bd06
  | 13, 9, 0 => 0x14c82100200400801000010000
  | 13, 8, 0 => 0x190501405c0d020120380a0400c020060140200c000013b2766293b2764ecb158a3628010020040080100200400800cb7a12271c65fa12769dab43178abef
  | 13, 7, 0 => 0x1802f056018140280380600900500c0001381b0260041402002a0440000c010921242484912524a4949292524a494929b736e6dcdba4949292524a495b6db9104907bb310f6512a2acaf70667c5015f52023f92
  | 13, 6, 0 => 0x182981000800580082802a812800000668cd19a3346699a334668cd19a52fccd4674105037b
  | 13, 5, 0 => 0x14800040400
  | 14, 9, 0 => 0xc801000010000
  | 14, 8, 0 => 0x400c0440b0200e03c0d0280980c0001c060140480003008011b24d8c99933266c8e89d1518b2974b2768cf85f0be17c30020040006fab702e47cb12d9f7e71f65e4818ba3f224d4a435981b78651307a31051d3b5c36690eb69e5341299e520bb051320f305ced0f75ba91070442221170
  | 14, 7, 0 => 0x108168260340481280405c0a80b00a0000d8060320081101c80301a0301e0280400300002402e0000e018020010040c4188310620c4248490c4188310620c41e83d09215630c6d8db24a4949e93d27a4f4b718630c7a100200430861311abaf49082e9449d565e59775d769e571da1b837ebf89987a62132824e6d3b421873fdc99c89a12d2ee4ebfd7faeba990362e66633bb634f3ea13fe1bc1aa84187cb47435e4fea071caa839a3a45b9c28ec1e9f868e803bccf7122334521897dbf9de1c891ac5eb77019bcdee45394e8e5343e0951e7e097aa50fd609bfb07b01170a
  | 14, 6, 0 => 0xc00980000e0040020001983306619a3346693354412190b6c174164
  | 15, 9, 0 => 0xc801000010000
  | 15, 8, 0 => 0x901c06022020200581e0681404c06000100300a01400038060083c0f025c5a90f2965a50021e43c96969b0f6d2f11e23c4788f89f13e20b1c1a941f1f8cf277fb0fe7c12245486ac41985359d85946387f1d9b9f50e0115be1a35705cf419246319938f6b2208a874a622e6175eae008d4de3b6ff02d29b
  | 15, 7, 0 => 0x118110120540902081e0081240301c0780b40700007403c0603006a0001401004e000000040400300e0180280201602c0581502a08010020056100258801002004008b1162805a8d51ea480959403566ace59eb4408d53aaa05aa8e89a4ae74ae5c4b50a59523134eb9277712584a83714c1c2acb0a2d637878c6e70f01b697b47d9755e784a607d7ece04e5fbf25797356457c5d8e358529ad88b37a226134bce427a8515aa2447f827bd5aa22351a6515edb89f0249c8fb46d90ca8c4cba0fe08a2fdd14586edbf2d52a98cf173d83edabdc75ef22845cacb695b34f9723be3822a038a2dc435815e57648e906e904e0367494fec90a4628c0e54f992928a36b24133a97d5153975d05d0456203fb9e8bc19fe1c0b824a6d3713def5e21afb977114ed69fac0a6feb923023ea4cd3c7bded21eb0fb3d383cf6524342cbdb7f133c49b38c4a7f52738ec55d9af06fa5c539520f215307b9
  | 15, 6, 0 => 0x2a02401900f00480402e80e02901d01901500802000900780201a01401200a00400403401401c00c0000700e01c0380700e03606c148290520a41483706e0dc1b84408811022044088148290bf17e3d905d135e6e6b879adf9d62c316e78bce3f553e325ed526656cff04134ff8ccd245a06a726302576969acfe640d816b74ce1fe5fc25ed62a632de1eb6f161361920aa44c2e11eb228ad870f4b3b5116590e8f4fde4d9dceb350e9471e9080cba
  | 15, 5, 0 => 0x4016005401400900400f0010018290520a4148290a41485216e9ce016ce26dc9cca1f19d03528b
  | 16, 9, 0 => 0x24c4200400801000010000
  | 16, 8, 0 => 0x380902a0980c0d020070180300a01006000009d98a44e9d93b2c56c50020040080100200400800a2502f13c9a4a775838be0321eb
  | 16, 7, 0 => 0x50098270180e01a82500a0081300d0180a00200004007c038000180200c0ec1d8580b0248490b01602c0750ea28457caf95f41e83d3326657caf999857a37ab737078d1310371c343e2e4d3df16d845b72382d4e0ba8db2893bbb0ef9a4daef1f5a9dd5d77ad038946c09e78e2f7ddcebca61d28ab8d672b5459ec9a005c6de7ce93bc922b51d2652c210159be
  | 16, 6, 0 => 0xa09a0340300d00c00b005004008001007e01e0000600300200002604c0982704e09c138270740e82684d09a1d03a07421c0a60a521134e47ff4631ae0fa09bdd444c7e28de3e29d568fdcdc942be56d14f8c30201a1b4c9539ee9df3adcf365df0dbf19
  | 17, 9, 0 => 0x13062100200400801000010000
  | 17, 8, 0 => 0x6412054100481005c070080e0300a0200500006008003907218e38e8011ca72556b918e3c778ef1de3bc780100200035a6c737d19ef18c7e2dfb1a69d12b961ca2b699aafa3b71e9e4353d8c
  | 17, 7, 0 => 0x940c81704808c068270440680a03300c0180102500a0840080c0580a81100c00001c000140380600400c0201702e05c1782f05e1182304608c1742e8740e828c518ba1a24009792f25e4bcdd1e93d28bd232a3574ba5801bae76be93cbf3e0c7e9eccc1459f1745c3eacbe57663827c8445132ab50222d4a9112a62383b612ffbd31c203417e7bdde4a162eba446ad4c89e8298b50ecf70605e990ab7f50454d747e607c2d3fe4058f00fbf024310d321a60dfb0ef66acb709df0141a95a91030672db828373f34eb85dfc01742d1fb
  | 17, 6, 0 => 0x2a80d80d80003002f00c00f00001c00b0040078000170200100180000801002004010020040080100300600c0180300801803008024099f8a0cbda4f4edede993198480330b736ab18cebefefb06842740c265cf3341d5d3f981e508a59172f02721a00e726d40abdd1911170e
  | 18, 9, 0 => 0x1a400801000010000
  | 18, 8, 0 => 0x500e0801e0702301816028080140200c00000060cc198cd20040119a66600e69cd39a79af35e6bcd8005f0001ef021a12e0f788ee1c34602f44375b70572416f2d90194eb
  | 18, 7, 0 => 0xc01302c0540480b00905e038020220020080601c07a0301c0040001102080700e00006014058040040280981d04e09c180300ae1843a07e1362b8608cb1d03a0790f21e44d4a91524008011d24d4c2a6d57189669e7a240fd589532e969130968c03f124bb924fccbd69eeba657c8d020c0fdf01758df8907278ebffd7adfaaeb813260308c049755a4607082b22a24b2397893b463c543c281720fdecad1df9e29d169bc2b9bd50ccb2971ccfef52ae1dd971978daf16b53d7a6dfc1aad35ff5cbd1bdfc20b10fdd45e3183c51ec9d8256d9f03106267e3f5d07bc11a94ec441dc880c5548756049f3bcc366920a843d9438200290b27860f8edbfee7ac1f480c5a43b12798c0a337a7bba0eaf617041a080b3eec2169d4ded88a7fecd19de8c56eb735b2e086478365228ad6c95790ad1dce6b8168fd923ac99eacc35203015b5702e7d62bdf1921615f4b7cfe711d6935e884a7529b57224e9abfead9a20c401f8df832da49d0ca
  | 18, 6, 0 => 0x1941600d00002201a417008c06015407800c0180640240080640700b00401e01d400016008c02011c0000a006020003c0200e0040000180300600c02c0580b01602c088110220440b81702e0700e0220440a01702e0660cc1c8440881282d8660cc1c83b87d1c82518c6c355842524b92dca40cb174f6b49ec4898f30f0bd78ca9760fb5717c4a3b2377caa31241d33473578eae9a252c6eb68ae8c6dd88da23cb1368fe53434f124f7f8a1886b76216ade78509d3a00a059d2f2998f5155bdaa8b2ae0c17f854116832d014f08e49a800616ee67f2fad60d0fe2b5f38a053d2bbaa0bb29d80afd0736e47adbc0da459daedc9b7f734a0388889d2d3378db751c529b2c1eab02ba372c586e6456880849d42208535d79cfc7d3d063a25ecaf8af5a4f8c650b08d040e98c8778f35ab4ff77aa9baf67d2cdc573ed01c7724c328dc0a6d76e5b373861487f0e16068e3b07e3e7
  | 18, 5, 0 => 0x740080b0160535ffe01fefa5b07da
  | 19, 8, 0 => 0x117358a8250f5902019ca23021228450a29552cc658eb9e8472cf59eb3d6dcebdd7bbf7bec6ef825ce157b8abdf66c8e79713153ee8db53ffb7240ae1b762f5c560c5bb1f81a993dede154bd26f2532fffcf14ac65acee24afa624bddc0153a4378b1d0f25c46539c044408b23c803bbfd825ffe44bc6704e808694fd12f349a0b93dca6266b9320b8515f18e05f68c1644906ef4b
  | 19, 7, 0 => 0x10320380882103a0581302008a0980c8110020280500e00a0101b01e0281001d000078090100300580a0020000200700a00c01006010020060100200500c018038080100200400fc218470a617c3706e0dc1c83b09613c2b4628f82464fcc91ad45691d2fa6e4dcac68e0009a6b9e38eb9627ea861aeb926cd494127653d9f830d165191f49f01bfaaed164b98164bbeebb088f1aba79ed190816d4d7faa5ef90a81bd160b4f709388bf7a426e0a8a2aa811e95f8f01f7a305fd8b99e34c6d9b59721669e4aee59eb4517b40ccfbb29636b90327375f247b7df07f0550f411ba57040cc406fad4b0ee2f63a770ab3bd4fb6fe914ca65afe0b6395c55a515a0bd6ac3e704a8018f0524f1ce05db3afc413c9f86329b36987cdd79e6d2686d275e443f1ec319b8cd742c189f0113eccdca1d50dcf0ea96b56b2f54b5e9b01f9becf1731afb6ff9e0bad8efcf2c5a92ec45ca0449bb12d82bddebe033ee54c3e7ddccef5ca2384a80e2aa0f6f27cdace708a37dd818fc97109626f0363499449b02061d1f249caee1a75f24dc747dab95914d7a6e8cdacc77ba4c2a888d26a12f608368c5c7da79d601c95b0daab50933033b7f66fb609b3fbb09601276a756d448d4ad2faf289b0c5a1d9362fa09c4c4268b89faecaebf24c017ba5d178453e87b74708ecf9ee06bb55750d40176a63565545ffb936be9a35c601ad9a59b374ea7579bb8f4f56e26978d1484b0fd0f53f5071fe9ae94e2e23a9cf00df8da3dac60e6151d2db824fa84b815cb30c36693741b635ce1e77b693e0229f71af663a5694d291c9c82a625694b0e520411f8599c1a4cda2453d7eec3a5a90b27e1d6f043e4e98d04645cc5a8e7402e7f35695b24a59dae73395127ccff99f0dd34946a80abdd0f355954d76950578d6b6c8d7d6d7ce40c955f9b78cd88bada4b540671c5bfd84aac32f09e13752af20ea0417f83f79dc3f9c0bcdd9703c8702bff413425e43a95f40080d6accffe1fac69c7adadc4773d263c416817c0f711f0011e6751d6fd3ac989223bccec7d395cf62a4b7f967f0a30f433b61017001dce5d5ee11c2efba070ff8a0c8b50c067e9007761016a32
  | 19, 6, 0 => 0x11009208806403a0160180301000ec07007c0520420900b809409c0000f00d20220100880180200a00100c80000540100280540040780740240500600000400300a0140280500a0140280a01e03c0780f01e03c0a0190320640c81e03c08c118290660f42104208e130288510ac16c2d8600d41a83808913a2c46a8a4935585d45596606168745ffffaf2b131c04d11c937e2c319cfae7f34e22cc542981622a944ec156868bacc4cb969d9651ab30fa7ba66981bde3aa04ec90561314fcabffdda7a3f88dac3737e0a165f21e83da712b53163f15d2ee0929ae144ce4c8016e8c41b6a8b1b171ee56e2fea37901ab6ac4cba6abb575faf73613358fd936f111247752ecb8f82c2ee2b387a5295fdfddc2c982a6aebd8748a0bddfc9c1d62385280ec7fcbe3fa5fc5a2ff31749c5e206ce9b0df098944d803c2e5da0aec43f6305e9d68d2038b4e46e63f2fad2ca9d137ce6019b48facf7d6345d6e848ad4fdf5d15696892729623b135d9e009b1a3e51c8404ffdaea6e98553a40773cfcb8a1f1b751450e8b31c00dda8cb15b98908a7d969beb47ded43a6bc98836aac9200b8edd332a9adaffdcf746a6b401bcdec79d425bbbbf423e3ea6e7b39b0cab15c7787ef1d8c0450dac
  | 19, 5, 0 => 0xc005002000c204401900e402a01c00300200a4058011004804400002200900a003403a00500001c0380700e01c0380700e01c0380701c0380703108c150310620e01c03f0a116c08f9eccaaa0c2a4c69550d3770c1ee6b5ac2c7aa7d1bab2d02d2bf4d05f8e99807ec5c29a9c26c9a575fb414c107010efc8013ffb1971b4c1430a635cb77666a5820dee4613826d2991c2f158cc7b665df9c0dd239b3c886dc0880a43103576cb9e9a72fdf32f8efccd701ad3afadc353742cfdbf9148b025ee6d8b0d444e494c6c6ebdc6c5059
  | 20, 9, 0 => 0xf4c00801000010000
  | 20, 8, 0 => 0x1703c0a050120400f008020280c0180002004530a616830667ceb1d65d6c1d9f391722e45e4be42275f44f3033693e1582fdf0c6265f65f849a985a622ce03b48956207b932fa593d683f4533a06cdbd1341e0463a3f8089a7fea90ede5f428d464e
  | 20, 7, 0 => 0x20440c80d0060700f8160140680701202e018008160080b01481e03a0101201404001000010010060060100480901a07c120280500c4188360b21883388210c22c570c51ae3a47d11524e518c71d64e4b5171097e06dc9dd82271e7e2765d41be5f5b595c6ab6d01527f7c5c60a23d6ff098ee2bc07057664da8b5373eaf2b5dfe90a71ce0333217482fd3cd6a5e85f2bc08034517634a2f1536c5ba63f881c5bafb588f54976457bb7eea9102f10c4fd406f7393e107fa4782d43ddf24fd8dc95c2a0c205afd50ea30713b1f705e984b95501ba73a80ed950b32d5eb0db917bb97792396d359cad3e9092bf3c4eb099a201cdfafe27e1f94210cdf8de5e63ebecdbbdbd90c6095d454ac9d9744db0c184e7fc773782087d248b62882782eba2a561b5ee1b4f60380a62aeb1566535b68180c361e555deb5e578e3435d0998ca272acec0961f764166237de59f7fd00b31c6ce66ef1e4c284196a472e56aed07640bc747efe572f4e4a3c2ac73a372bb3633f3832baa8de7aef7cf057cfcff839b05abd664e906232928ea425ffcec68b473fa9d36b90a2188642cfe80ed6f71ebb6070083c1ed9e03b13e47024467ab365e902f7ca5c68672aa37892eb11fedff5eed749b4975c7e9d24c3070c5fbad4fb49a46acf094d923c34c81df35ed4908930605223b70ec325c512d1b09316af288882d5ef8547cb0cf2c06ea72d4fa609a016bf37c2694d6c32baea5e0fdc587195c9aaf2eac7deef4d3f81a344fa42dce0b8f45b68f04f58fc699edead6eea564f4c698895d46458420a330730bc3fb562eba2ff8673aecb004fca1
  | 20, 6, 0 => 0x381e81e81601200981c81981481080f00080200481480401c02402201580402e80600002a01a00f00500500000501900c01400801801000c000010020040080100500a0140280500a0140600f0220580d8200400801282505a0bc1a0340680d01a03c07c0f82e0700e41f84b8b39a0020d4be3972e92dc1f27c5b69c20d8bd4b3d00f647ae45dd88e4f4e2370c20390025b02fe6a9a481d93b27f48bdecc3fddc463a5ec3cf9a236d351b01d03ad8eab84beb0d66c8012e64c0e39334ac0a85c55081de8665137e650c3314a7d9c2b7ae7b701011f80fff1eee6f95dc64d1dc9ebbcbab21556094a8db0845c241b0985b484517ccb3b330815b1f960ec0d87086ad69ecc8168f1123f06f60774099bb3fc0c23f9990feefd3d9964eb44ff1635d454927802722dece5c4251691a7e2c51cdcb441f8d33663ec6605a375ccf961d1d77f6821fbd2f29e4f366ba5f43b2b82fa76abcd545901f72e02f146b00dd797947adf9c290f20e5378687647548e523be87bef2ecf39f34dca3450303f2c0d4ab2201d5fb0cc1b584f9a0d0cd46999b4913a4351667dce1e9f2d702c6bb6dbef58f17b5f3a5f69295c1d3cd825a221af1d9e28e59d107769124f1278fec9e1b505bddf581c3ec94c484d942b32ea867a5917bf6879ef4dedc4db9093ac6cd0b651e79207c9dbc2e1d16afccd3aeb43b8a0a7892fe0423d07c4f13f3cce9a09318af7f32b3084a5512cf18cc1a6edefe8438c67cb148b3f36e0d1c03ed8935e4333989cafce010bb24c1c00678ad853924e7f46cf39f69512978a977160a901fd6898e59e6fdfbabc8f3f77b861b9dc1530b5af1d81bee3cb53cddaa35772833f4a1284cc94bb01c1c8ae80114746d
  | 20, 5, 0 => 0x681c408001003800c00400b0050806001805e00801100c8032032004802403400001480000c0180300e01c0380e0220440f044088138288510a81502d85f0c41943ef1802d0c5a5695a1505a16e63d6cf962204da97842c0dfbd271704d99030097ee0f2cae8120c1bb2941bdbd7bc68acbba072fbaaecb5f7f898955badb25c9b81e0a7857511a0b6f7c6de93888878b668859b2a37d727fa9b74dada02e0828fa28db79df35c4127b5e1a06ffca08d1e734b1851acff07f2c399dd1c3f0607ccdb706b75cadc019ebfeb53a139d016502995c95b85786e722ab0dd85455e8af40d0409d4a0fcd1c5c20ce766a61ecf37e7fe646249d122ac3928016d1ef7bd72b1863f7774ee6ad50372d58252db921c8b9915aefdcdf01ed4c0b6ccba3d8292ce41ffcd93d0ac3b2a22727cc3dcf8330178f001675b4be4dd3f26e19fabe668cb7a15ae9481c58ffc99079d49734a846ebf38bac0e4d3043a24
  | 20, 4, 0 => 0x201a00c0500a10013d36015db6fc36f335015db6015db6015db6015db6
  | 21, 9, 0 => 0x3000010000
  | 21, 8, 0 => 0x2007014038220581007818068120080601402030080000a0600c018062248aa96e39e73d3126267aedde7bcf7d0fa1f440022b21347bec8508e52bfa79451437c494fe9053529109268e882876ac36f729d02c2017747127fc9f634eed05127c52569894cfda430141fd3ed
  | 21, 7, 0 => 0x1081281d02a004148240880a01d01407c0101101a0200c80002c0680700202500e0100c0000180200a0100600c0180300601803008c1182f08e1482909914a2946a0eb2344c8a514a2c2584d41d73dc905382da5b43648a2aa4d4c5512a888530ba30f7e09be0056f326050fc49cd2fcad465d1698a11e17fae4e80426e327b96f7b30c6391e526a137451a5ef863dd2c4ab746462786c8ffaf7af6d05555663247fd787d60413078558a51a4e4a8e92c66a1011d83602347701f8a4c94065afee972fa7824539ded33966204a731634e65e36a9808b17802e96696fd4257e8995fd179b6868453edc2158ca7c7541104f575d90d8a6c7f179022250dce70f95fa795fcad029c44dc05628975da6a29f8cb26a2bbc9bc91bff81db23c9380e96084f915756393f5b92414c903f520
  | 21, 6, 0 => 0xa40920980800d00b007c06406c04404403402a01001400806005804803003802c0080001100200000903a0740e81d0760ec1d83b0760ec1d83b0760ec1d83b0b01602c0580b01602c0580ea1d4580cd1693234fec7bb108edca5079da082b211ee5baad1a3fd9e4e41892c0c11120a943a13321e0cfbe5009a069d2d72008c0e1e91803023d15
  | 22, 9, 0 => 0x2c2200400801000010000
  | 22, 8, 0 => 0xb0240a8160401e0000c0600a010140400400238638e39c738eaad7238e78ef1de3c00801002000300e53994011cc159703effae42cc163a28dc73f5702c1ed
  | 22, 7, 0 => 0x202c0b8130040680402c04a008028060040540b01005204c020040400000e01802804006008108420841083186310821073908210420a514a2945acb596b2d67393a2b65f0be1adb7c77c96416501e0917d2856fa742afb938b040f028180d81921849e19844dfab35868634f9af2672c110a580a8dbabc683aad08fb307cb92a6fead6812ce12a421140764268bb94456ed93dfddd180f203cfd7
  | 22, 6, 0 => 0x100e80f40b40900680600e00380b80980340000000c01000580000608c1182304608c1186a0d42344688d11a2347b91a2344689f1959e3a4a04a464a15df4af7323160d26faa318cde78c04b33f9bb30b65d5a7e3d47520947b0f0684
  | 23, 9, 0 => 0x2a44200400801000010000
  | 23, 8, 0 => 0x701a05c150481204400028140380c020060140200800390721c738e71d1cae45c8d55e3bc778ef1de3bc778f00200053b95750f55e0b586c261f00257ce7d0219b7fd2715af0a7873c9a6c
  | 23, 7, 0 => 0x82804c0780b0120100c8140070560941380100201c0203806c090110040000a0050000380600a00c0203606c0d81b03606c1b03606c144288510a2144360869432866bcd79af43694543a875e6bcd94328728266d1920eb18d43644d250455637c870ea0c14d77df2ee34009b9b9c73a417e2713f94e36e2956cefc607ae045d921df5108dbb43601d
  | 23, 6, 0 => 0x302582601000f80400400002801a00b006804014013000220440881102204408822444889112224668cd222eecc3f69077e48ea19f9e3eb2c9be037ded
  | 23, 5, 0 => 0xa60cc199ce02967c
  | 24, 9, 0 => 0x2801000010000
  | 24, 8, 0 => 0xd0300a024050180400a0100003006002e2ae18535c70af5debbd77aef5e004008006815ca06191c1452f660a46162520aa850268415d5
  | 24, 7, 0 => 0x20380481a0340401001e0180d8028000000b4020300080a00c0270080500800f00002022044110320641502a076172324648fc25c4fca81933ce8211da3b4da9f94fa9f5607a3863bc609df404a0525eabbce8880b673c4c58c0f00eb03febb5e1a1b9efa42305b8ea5f54d381d67922e47ed84765c2e14aeb9ba522eb911a04915cfde804c376f65bfe4b6d1079b04ddf21e436a3ecc2c8bbab36eee9db790c31d9257534e806aa582651a53e49e5020107c6ca28a510fc11f28b3bee6a872691c642c9b4837509a6c303360ac96a9ae9c8687e116e041908
  | 24, 6, 0 => 0x12807802403c0001801100c00d005c02c0001400a00400800000e0020060640c819032064190320640c82584b096190320640fa1f44b09615eaed3a055bf9fbd04bd42ff52b5d89f1fc2cf3ed095583e49592e6bc8102f0a3d6eae8359b7101a89373ae3c39014439
  | 25, 9, 0 => 0x2801000010000
  | 25, 8, 0 => 0x3c0e0300b02809020070180300a01006000009592b556c0195b5570100200400801002004008005a313f91fe6f1c7c9d50cdf59fb4c52059578b1bf3f8
  | 25, 7, 0 => 0x3604c0680e0380200580700900801400000058070140300480800c00c01601c00094128250dc248490b716e2dc5b8b716e2dc9294936e76ced9db49292524b00600623bc17406a9fc432bd75b0cb791c015945d7d3a1ba11b21d26baddb08f79a03d0a32650f72f5af898aab7298e24375c9ff158f4cd6c1dfc75a0978729ab40ed484b3
  | 25, 6, 0 => 0x5404a04803c01a01b00b000010801002004008010040080280500e9af9d5a681c7d
  | _, _, _ => 0

def auxPoolMetadata : Nat → Nat → Nat
  | 0, 10 => 0x4210000180020001
  | 0, 9 => 0x282500013000d0021
  | 0, 8 => 0x2d460017a801b0174
  | 0, 7 => 0x31260016000320161
  | 0, 6 => 0x350500085802b012c
  | 1, 10 => 0x4210000180020001
  | 1, 9 => 0x28240000c000b0018
  | 1, 8 => 0x2c25000a0001700a3
  | 1, 7 => 0x3125000e7001b0112
  | 1, 6 => 0x10230001300090054
  | 2, 10 => 0x4210000180020001
  | 2, 9 => 0x282500015000f0021
  | 2, 8 => 0x2d4600180801d0173
  | 2, 7 => 0x31460013d802c0132
  | 2, 6 => 0x34250005d002d00b0
  | 2, 5 => 0x38220000700040034
  | 3, 10 => 0x10210000180030001
  | 3, 9 => 0x28250000c000c0012
  | 3, 8 => 0x2c260009f001a00a6
  | 3, 7 => 0x3025000900028009f
  | 3, 6 => 0x342400010800f002f
  | 4, 10 => 0x10210000180030001
  | 4, 9 => 0x282500010800d001a
  | 4, 8 => 0x2d2600167801d016e
  | 4, 7 => 0x3146001c6003501c2
  | 4, 6 => 0x3525000c5003a015f
  | 4, 5 => 0x3821000090002005c
  | 5, 10 => 0x14210000180020001
  | 5, 9 => 0x28250001b80150022
  | 5, 8 => 0x2d4600235002701f2
  | 5, 7 => 0x3166002b400380281
  | 5, 6 => 0x35250012f804801a4
  | 5, 5 => 0x38230002a000f00ed
  | 6, 10 => 0x14210000180020001
  | 6, 9 => 0x282500013800f0019
  | 6, 8 => 0x2c26000cd802300b4
  | 6, 7 => 0x3026000440029003d
  | 6, 6 => 0x34220000280050005
  | 7, 10 => 0x4210000180020001
  | 7, 9 => 0x282500014000f0021
  | 7, 8 => 0x2d4600123801a0113
  | 7, 7 => 0x302600109002e00e7
  | 7, 6 => 0x342500062802c00aa
  | 7, 5 => 0x3821000050003002b
  | 8, 10 => 0x10210000180030001
  | 8, 9 => 0x2825000138010001a
  | 8, 8 => 0x2c2600119002200ff
  | 8, 7 => 0x3026000ed003100d4
  | 8, 6 => 0x3424000380028006c
  | 8, 5 => 0x34210000300010013
  | 9, 10 => 0x10210000180020001
  | 9, 9 => 0x28250001e00150024
  | 9, 8 => 0x2d4600217002801c6
  | 9, 7 => 0x31660029a00420244
  | 9, 6 => 0x3525000c7804b0131
  | 9, 5 => 0x38240001a00180056
  | 9, 4 => 0x34210000300010018
  | 10, 10 => 0x10210000180030001
  | 10, 9 => 0x282400010000b0019
  | 10, 8 => 0x2d460016f80230157
  | 10, 7 => 0x3025000b1003200c3
  | 10, 6 => 0x3424000188018003e
  | 10, 5 => 0x3422000028003000f
  | 11, 9 => 0x8210000180030001
  | 11, 8 => 0x282400009000f0012
  | 11, 7 => 0x2c260001f801b0018
  | 11, 6 => 0x10230000380060009
  | 12, 9 => 0x4210000180010001
  | 12, 8 => 0x28250001d00130029
  | 12, 7 => 0x2c260003f80200034
  | 12, 6 => 0x302300004800e0005
  | 12, 5 => 0xc210000180010003
  | 13, 9 => 0x10210000180050001
  | 13, 8 => 0x2824000078012000d
  | 13, 7 => 0x2c250000a00170007
  | 13, 6 => 0x302300004000a0005
  | 13, 5 => 0x10210000180010002
  | 14, 9 => 0x8210000180020001
  | 14, 8 => 0x28250001d80140021
  | 14, 7 => 0x2c26000400022002a
  | 14, 6 => 0x3023000040007000a
  | 15, 9 => 0x8210000180020001
  | 15, 8 => 0x28250001f80150022
  | 15, 7 => 0x2c260007c80210060
  | 15, 6 => 0x30250002e001c004b
  | 15, 5 => 0x34230000700080019
  | 16, 9 => 0x10210000180040001
  | 16, 8 => 0x282400006800f000d
  | 16, 7 => 0x2c260002780160023
  | 16, 6 => 0x30250001800110035
  | 17, 9 => 0x10210000180050001
  | 17, 8 => 0x28250000e00120012
  | 17, 7 => 0x2c260003b0020002c
  | 17, 6 => 0x30240001a80130040
  | 18, 9 => 0x8210000180030001
  | 18, 8 => 0x28240000d00100014
  | 18, 7 => 0x2c2600089001e006a
  | 18, 6 => 0x302500072002400b4
  | 18, 5 => 0x3421000048002002e
  | 19, 8 => 0x1425000370012003f
  | 19, 7 => 0x2d460014d00260104
  | 19, 6 => 0x3026000a1802b00ca
  | 19, 5 => 0x34240004100180092
  | 20, 9 => 0xc210000180030001
  | 20, 8 => 0x28250001c800f0025
  | 20, 7 => 0x2c26000f7801e00e5
  | 20, 6 => 0x3125000f80026019d
  | 20, 5 => 0x3505000858016012f
  | 20, 4 => 0x30210000b0002006b
  | 21, 9 => 0x4210000180010001
  | 21, 8 => 0x28250001c0013002a
  | 21, 7 => 0x2c260006a801f0057
  | 21, 6 => 0x30250001a801c0023
  | 22, 9 => 0xc210000180040001
  | 22, 8 => 0x28250000b800f0012
  | 22, 7 => 0x2c2600027801b001f
  | 22, 6 => 0x3025000138012001d
  | 23, 9 => 0x10210000180040001
  | 23, 8 => 0x28250000d80120012
  | 23, 7 => 0x2c260001a801e0013
  | 23, 6 => 0x302400008800f000f
  | 23, 5 => 0x1021000020002000a
  | 24, 9 => 0x4210000180020001
  | 24, 8 => 0x28240000a000d0019
  | 24, 7 => 0x2c26000488019003d
  | 24, 6 => 0x30240001700140029
  | 25, 9 => 0x4210000180020001
  | 25, 8 => 0x28240000a800f0018
  | 25, 7 => 0x2c26000208018001c
  | 25, 6 => 0x30230000400090008
  | _, _ => 0

def auxPoolSpecs (j cap : Nat) : Nat → Nat → List (Nat × Nat) :=
  ransSpecs (auxPoolWords j) (auxPoolMetadata j) 16 cap

abbrev por101PoolSpecs := auxPoolSpecs 0 21
abbrev por112PoolSpecs := auxPoolSpecs 1 16
abbrev por102PoolSpecs := auxPoolSpecs 2 22
abbrev por114PoolSpecs := auxPoolSpecs 3 21
abbrev por104PoolSpecs := auxPoolSpecs 4 24
abbrev por105PoolSpecs := auxPoolSpecs 5 27
abbrev por115PoolSpecs := auxPoolSpecs 6 25
abbrev pan001PoolSpecs := auxPoolSpecs 7 18
abbrev pan004PoolSpecs := auxPoolSpecs 8 22
abbrev pan005PoolSpecs := auxPoolSpecs 9 25
abbrev pna045PoolSpecs := auxPoolSpecs 10 25
abbrev p10an003PoolSpecs := auxPoolSpecs 11 16
abbrev p10an023PoolSpecs := auxPoolSpecs 12 21
abbrev p10an045PoolSpecs := auxPoolSpecs 13 13
abbrev p10and001PoolSpecs := auxPoolSpecs 14 18
abbrev p10and002PoolSpecs := auxPoolSpecs 15 19
abbrev p10and003PoolSpecs := auxPoolSpecs 16 15
abbrev p10and004PoolSpecs := auxPoolSpecs 17 13
abbrev p10and005PoolSpecs := auxPoolSpecs 18 18
abbrev p10and012PoolSpecs := auxPoolSpecs 19 18
abbrev p10and014PoolSpecs := auxPoolSpecs 20 12
abbrev p10and015PoolSpecs := auxPoolSpecs 21 18
abbrev p10and045PoolSpecs := auxPoolSpecs 22 12
abbrev p10na004PoolSpecs := auxPoolSpecs 23 15
abbrev p10na005PoolSpecs := auxPoolSpecs 24 14
abbrev p10or103PoolSpecs := auxPoolSpecs 25 16
def por101Cuts : List Nat := [416,417,1,3,6,10,11,15,18,19,22,26,30,34,35,65,81,98,121,122,148]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem por101Low : Lower true (roots por101Atlas) (target por101Atlas) 11 := by
  apply pCert (g:=por101Atlas) (r:=asRow por101Pos) (s:=asRow por101Neg) (w:=[(6,7),(4,7),(3,7),(6,14),(4,20),(6,38)])
    (ids:=por101Cuts) (specs:=por101PoolSpecs) (by decide +kernel)
  apply pFrames (g:=por101Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def por112Cuts : List Nat := [417,418,1,3,5,26,30,34,35,39,65,81,133,146,148,181]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem por112Low : Lower true (roots por112Atlas) (target por112Atlas) 11 := by
  apply pCert (g:=por112Atlas) (r:=asRow por112Pos) (s:=asRow por112Neg) (w:=[(6,7),(5,7),(1,7),(6,14),(5,21),(6,38)])
    (ids:=por112Cuts) (specs:=por112PoolSpecs) (by decide +kernel)
  apply pFrames (g:=por112Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def por102Cuts : List Nat := [416,418,3,5,6,10,11,15,18,19,21,38,39,42,47,65,98,121,122,133,146,181]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem por102Low : Lower true (roots por102Atlas) (target por102Atlas) 11 := by
  apply pCert (g:=por102Atlas) (r:=asRow por102Pos) (s:=asRow por102Neg) (w:=[(6,7),(5,7),(2,7),(6,14),(5,21),(6,38)])
    (ids:=por102Cuts) (specs:=por102PoolSpecs) (by decide +kernel)
  apply pFrames (g:=por102Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def por114Cuts : List Nat := [417,420,1,3,13,22,26,29,30,34,35,41,51,59,65,81,126,148,152,166,195]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem por114Low : Lower true (roots por114Atlas) (target por114Atlas) 11 := by
  apply pCert (g:=por114Atlas) (r:=asRow por114Pos) (s:=asRow por114Neg) (w:=[(4,5),(20,22),(1,5),(4,12),(4,22),(4,36)])
    (ids:=por114Cuts) (specs:=por114PoolSpecs) (by decide +kernel)
  apply pFrames (g:=por114Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def por104Cuts : List Nat := [416,420,3,6,10,11,13,15,18,19,29,41,49,51,58,59,65,98,121,122,126,152,166,187]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem por104Low : Lower true (roots por104Atlas) (target por104Atlas) 11 := by
  apply pCert (g:=por104Atlas) (r:=asRow por104Pos) (s:=asRow por104Neg) (w:=[(20,21),(4,6),(2,6),(18,26),(4,21),(8,40)])
    (ids:=por104Cuts) (specs:=por104PoolSpecs) (by decide +kernel)
  apply pFrames (g:=por104Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def por105Cuts : List Nat := [416,421,3,6,10,11,15,17,18,19,33,35,45,47,53,55,59,65,98,119,121,122,126,146,148,166,195]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem por105Low : Lower true (roots por105Atlas) (target por105Atlas) 11 := by
  apply pCert (g:=por105Atlas) (r:=asRow por105Pos) (s:=asRow por105Neg) (w:=[(40,41),(4,6),(2,6),(18,26),(4,20),(8,41)])
    (ids:=por105Cuts) (specs:=por105PoolSpecs) (by decide +kernel)
  apply pFrames (g:=por105Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def por115Cuts : List Nat := [417,421,1,3,17,19,22,26,30,33,34,35,45,47,53,55,59,65,81,119,121,126,146,187,195]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem por115Low : Lower true (roots por115Atlas) (target por115Atlas) 11 := by
  apply pCert (g:=por115Atlas) (r:=asRow por115Pos) (s:=asRow por115Neg) (w:=[(4,5),(36,38),(1,5),(4,12),(4,20),(4,38)])
    (ids:=por115Cuts) (specs:=por115PoolSpecs) (by decide +kernel)
  apply pFrames (g:=por115Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def pan001Cuts : List Nat := [410,417,1,3,5,9,13,16,17,22,26,30,35,65,81,119,126,148]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pan001Low : Lower true (roots pan001Atlas) (target pan001Atlas) 11 := by
  apply pCert (g:=pan001Atlas) (r:=asRow pan001Pos) (s:=asRow pan001Neg) (w:=[(6,7),(12,14),(3,7),(6,14),(6,22),(6,38)])
    (ids:=pan001Cuts) (specs:=pan001PoolSpecs) (by decide +kernel)
  apply pFrames (g:=pan001Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def pan004Cuts : List Nat := [410,420,1,5,9,13,15,16,17,29,41,49,51,59,81,98,119,126,152,166,187,195]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pan004Low : Lower true (roots pan004Atlas) (target pan004Atlas) 11 := by
  apply pCert (g:=pan004Atlas) (r:=asRow pan004Pos) (s:=asRow pan004Neg) (w:=[(20,21),(12,14),(10,14),(6,14),(6,22),(6,38)])
    (ids:=pan004Cuts) (specs:=pan004PoolSpecs) (by decide +kernel)
  apply pFrames (g:=pan004Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def pan005Cuts : List Nat := [410,421,1,5,9,13,16,17,19,33,35,45,47,53,55,59,81,119,121,126,146,148,166,187,195]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pan005Low : Lower true (roots pan005Atlas) (target pan005Atlas) 11 := by
  apply pCert (g:=pan005Atlas) (r:=asRow pan005Pos) (s:=asRow pan005Neg) (w:=[(40,41),(12,14),(10,14),(6,14),(6,22),(6,38)])
    (ids:=pan005Cuts) (specs:=pan005PoolSpecs) (by decide +kernel)
  apply pFrames (g:=pan005Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def pna045Cuts : List Nat := [415,420,13,15,16,18,29,34,41,46,49,51,52,54,58,59,81,98,122,126,152,166,181,187,195]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pna045Low : Lower true (roots pna045Atlas) (target pna045Atlas) 11 := by
  apply pCert (g:=pna045Atlas) (r:=asRow pna045Pos) (s:=asRow pna045Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(5,21),(19,51)])
    (ids:=pna045Cuts) (specs:=pna045PoolSpecs) (by decide +kernel)
  apply pFrames (g:=pna045Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10an003Cuts : List Nat := [410,419,1,5,11,13,16,17,25,51,55,81,122,126,133,152]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10an003Low : Lower true (roots p10an003Atlas) (target p10an003Atlas) 10 := by
  apply pCert (g:=p10an003Atlas) (r:=asRow p10an003Pos) (s:=asRow p10an003Neg) (w:=[(28,29),(12,14),(10,14),(6,14),(6,22),(6,38)])
    (ids:=p10an003Cuts) (specs:=p10an003PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10an003Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10an023Cuts : List Nat := [412,419,6,9,11,22,25,39,41,45,51,54,55,65,98,119,122,133,148,152,187]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10an023Low : Lower true (roots p10an023Atlas) (target p10an023Atlas) 10 := by
  apply pCert (g:=p10an023Atlas) (r:=asRow p10an023Pos) (s:=asRow p10an023Neg) (w:=[(28,29),(12,14),(10,14),(18,26),(10,26),(9,41)])
    (ids:=p10an023Cuts) (specs:=p10an023PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10an023Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10an045Cuts : List Nat := [414,421,17,19,30,33,42,45,53,55,59,119,121]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10an045Low : Lower true (roots p10an045Atlas) (target p10an045Atlas) 10 := by
  apply pCert (g:=p10an045Atlas) (r:=asRow p10an045Pos) (s:=asRow p10an045Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(35,51),(6,38)])
    (ids:=p10an045Cuts) (specs:=p10an045PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10an045Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and001Cuts : List Nat := [410,411,1,5,9,13,16,17,21,25,29,33,81,119,126,133,146,152]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and001Low : Lower true (roots p10and001Atlas) (target p10and001Atlas) 10 := by
  apply pCert (g:=p10and001Atlas) (r:=asRow p10and001Pos) (s:=asRow p10and001Neg) (w:=[(20,21),(12,14),(10,14),(6,14),(5,21),(6,38)])
    (ids:=p10and001Cuts) (specs:=p10and001PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and001Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and002Cuts : List Nat := [410,412,1,5,6,9,13,16,17,22,41,45,65,81,98,119,126,148,187]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and002Low : Lower true (roots p10and002Atlas) (target p10and002Atlas) 10 := by
  apply pCert (g:=p10and002Atlas) (r:=asRow p10and002Pos) (s:=asRow p10and002Neg) (w:=[(40,41),(12,14),(10,14),(6,14),(6,22),(6,38)])
    (ids:=p10and002Cuts) (specs:=p10and002PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and002Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and003Cuts : List Nat := [410,413,1,5,9,10,13,16,17,26,81,119,121,126,181]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and003Low : Lower true (roots p10and003Atlas) (target p10and003Atlas) 10 := by
  apply pCert (g:=p10and003Atlas) (r:=asRow p10and003Pos) (s:=asRow p10and003Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(5,21),(6,38)])
    (ids:=p10and003Cuts) (specs:=p10and003PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and003Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and004Cuts : List Nat := [410,414,1,5,9,13,16,17,30,42,81,119,126]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and004Low : Lower true (roots p10and004Atlas) (target p10and004Atlas) 10 := by
  apply pCert (g:=p10and004Atlas) (r:=asRow p10and004Pos) (s:=asRow p10and004Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(6,22),(6,38)])
    (ids:=p10and004Cuts) (specs:=p10and004PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and004Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and005Cuts : List Nat := [410,415,1,5,9,13,16,17,18,34,46,52,54,81,119,122,126,181]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and005Low : Lower true (roots p10and005Atlas) (target p10and005Atlas) 10 := by
  apply pCert (g:=p10and005Atlas) (r:=asRow p10and005Pos) (s:=asRow p10and005Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(5,21),(6,38)])
    (ids:=p10and005Cuts) (specs:=p10and005PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and005Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and012Cuts : List Nat := [411,412,6,21,22,25,29,33,41,45,65,98,133,146,148,152,166,187]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and012Low : Lower true (roots p10and012Atlas) (target p10and012Atlas) 10 := by
  apply pCert (g:=p10and012Atlas) (r:=asRow p10and012Pos) (s:=asRow p10and012Neg) (w:=[(20,21),(24,26),(17,21),(18,26),(5,21),(9,41)])
    (ids:=p10and012Cuts) (specs:=p10and012PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and012Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and014Cuts : List Nat := [411,414,21,25,29,30,33,42,133,146,152,166]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and014Low : Lower true (roots p10and014Atlas) (target p10and014Atlas) 10 := by
  apply pCert (g:=p10and014Atlas) (r:=asRow p10and014Pos) (s:=asRow p10and014Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(5,21),(6,38)])
    (ids:=p10and014Cuts) (specs:=p10and014PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and014Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and015Cuts : List Nat := [411,415,16,18,21,25,29,33,34,52,54,81,122,133,146,152,166,181]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and015Low : Lower true (roots p10and015Atlas) (target p10and015Atlas) 10 := by
  apply pCert (g:=p10and015Atlas) (r:=asRow p10and015Pos) (s:=asRow p10and015Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(5,21),(9,41)])
    (ids:=p10and015Cuts) (specs:=p10and015PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and015Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10and045Cuts : List Nat := [414,415,16,18,30,42,52,54,58,81,122,181]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10and045Low : Lower true (roots p10and045Atlas) (target p10and045Atlas) 10 := by
  apply pCert (g:=p10and045Atlas) (r:=asRow p10and045Pos) (s:=asRow p10and045Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(5,21),(6,38)])
    (ids:=p10and045Cuts) (specs:=p10and045PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10and045Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10na004Cuts : List Nat := [414,416,3,6,10,11,15,18,19,30,42,65,98,121,122]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10na004Low : Lower true (roots p10na004Atlas) (target p10na004Atlas) 10 := by
  apply pCert (g:=p10na004Atlas) (r:=asRow p10na004Pos) (s:=asRow p10na004Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(5,21),(6,38)])
    (ids:=p10na004Cuts) (specs:=p10na004PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10na004Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10na005Cuts : List Nat := [415,416,3,6,10,11,15,16,19,46,65,81,98,181]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10na005Low : Lower true (roots p10na005Atlas) (target p10na005Atlas) 10 := by
  apply pCert (g:=p10na005Atlas) (r:=asRow p10na005Pos) (s:=asRow p10na005Neg) (w:=[(6,7),(5,7),(3,7),(6,14),(5,21),(9,41)])
    (ids:=p10na005Cuts) (specs:=p10na005PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10na005Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel


def p10or103Cuts : List Nat := [416,419,3,6,9,10,15,18,19,25,39,65,98,119,133,152]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem p10or103Low : Lower true (roots p10or103Atlas) (target p10or103Atlas) 10 := by
  apply pCert (g:=p10or103Atlas) (r:=asRow p10or103Pos) (s:=asRow p10or103Neg) (w:=[(28,29),(4,6),(2,6),(18,27),(4,20),(9,41)])
    (ids:=p10or103Cuts) (specs:=p10or103PoolSpecs) (by decide +kernel)
  apply pFrames (g:=p10or103Atlas)
  intro k
  fin_cases k <;> intro block <;> fin_cases block
  all_goals as_aux_lemma => decide +kernel
def symWeakFixedIndex (j : Nat) : Nat := if j < 12 then j + 410 else j - 12

def symWeakFixedMatch (j : Nat) : Bool :=
  let c := symWeakFixedIndex j
  decide (c < 422 ∧ repeatWord (selectedCut j).1 = cfDomain c ∧ (selectedCut j).2 = cfBound c)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem symWeakFixedMatches : (List.range 212).all symWeakFixedMatch = true := by decide +kernel

private theorem symWeakFixedRoots : roots gbAtlas = cfGlobalRoots := by decide +kernel

private theorem symWeakFixedTarget : target gbAtlas = cfGlobalTarget := rfl

theorem symWeakFixedSlice {j : Nat} (hj : j < 212) :
    Slice true (roots gbAtlas) (target gbAtlas) (repeatWord (selectedCut j).1) (selectedCut j).2 := by
  have test := List.all_eq_true.mp symWeakFixedMatches j (List.mem_range.mpr hj)
  simp only [symWeakFixedMatch, decide_eq_true_eq] at test
  rw [symWeakFixedRoots, symWeakFixedTarget, test.2.1, test.2.2]
  exact cfGlobalSlice (symWeakFixedIndex j) test.1 (cfLower (symWeakFixedIndex j) test.1)

theorem symWeakSelectedSlices
    (partialSlices : ∀ j, 212 ≤ j → j < 268 →
      Slice true (roots gbAtlas) (target gbAtlas) (repeatWord (selectedCut j).1) (selectedCut j).2) :
    ∀ j < 268,
      Slice true (roots gbAtlas) (target gbAtlas) (repeatWord (selectedCut j).1) (selectedCut j).2 := by
  intro j hj
  by_cases hf : j < 212
  · exact symWeakFixedSlice hf
  · exact partialSlices j (Nat.le_of_not_gt hf) hj
def pdFromAtlas (g : Atlas) : List Sig × Sig := (roots g,target g)
def pdBase : Nat → List Sig × Sig
  | 0 => pdFromAtlas por101Atlas
  | 1 => pdFromAtlas por112Atlas
  | 2 => pdFromAtlas por102Atlas
  | 3 => pdFromAtlas por114Atlas
  | 4 => pdFromAtlas por104Atlas
  | 5 => pdFromAtlas por105Atlas
  | 6 => pdFromAtlas por115Atlas
  | 7 => pdFromAtlas pan001Atlas
  | 8 => pdFromAtlas pan004Atlas
  | 9 => pdFromAtlas pan005Atlas
  | 10 => pdFromAtlas pna045Atlas
  | 11 => (p10an002Roots,p10an002Target)
  | 12 => pdFromAtlas p10an003Atlas
  | 13 => (p10an012Roots,p10an012Target)
  | 14 => (p10an014Roots,p10an014Target)
  | 15 => pdFromAtlas p10an023Atlas
  | 16 => pdFromAtlas p10an045Atlas
  | 17 => pdFromAtlas p10and001Atlas
  | 18 => pdFromAtlas p10and002Atlas
  | 19 => pdFromAtlas p10and003Atlas
  | 20 => pdFromAtlas p10and004Atlas
  | 21 => pdFromAtlas p10and005Atlas
  | 22 => pdFromAtlas p10and012Atlas
  | 23 => pdFromAtlas p10and014Atlas
  | 24 => pdFromAtlas p10and015Atlas
  | 25 => pdFromAtlas p10and045Atlas
  | 26 => pdFromAtlas p10na004Atlas
  | 27 => pdFromAtlas p10na005Atlas
  | 28 => (p10na014Roots,p10na014Target)
  | 29 => (p10na015Roots,p10na015Target)
  | 30 => pdFromAtlas p10or103Atlas
  | 31 => (p10or145Roots,p10or145Target)
  | _ => ([],zero)
def pdRoots (j : Nat) := (pdBase j).1
def pdTarget (j : Nat) := (pdBase j).2
def pdBound (j : Nat) : Nat := if j < 11 then 11 else 10
def pdInfo (j : Nat) : Nat := (0xb161a787a383b0a48444a080604020b26a86466242b3a28222a5a18185414521 >>> (8*j)) % 256
def pdDomainBase (j : Nat) : Sig :=
  let c := pdInfo j
  let a := inputs.getD (c/4%8) zero
  let b := inputs.getD (c/32) zero
  match c%4 with
  | 0 => neg (a &&& b)
  | 1 => a ||| b
  | 2 => neg (a &&& neg b)
  | _ => neg (neg a &&& b)
def pdMap (j : Nat) : List Move :=
  let c := pdInfo j
  let d := neg (pdDomainBase j)
  let step := Fin.ofNat 512 (2^(if c%4=3 then c/32 else c/4%8))
  if c%4=1 then [(d,zero,step)] else [(zero,d,step)]
def pdSym : List Move := [swapRows 48,swapRows 33]
def pdCode (j : Nat) : Nat := (0x7def5df1cedbe9a6786375d6d55d144d2cb14503efb8eb4db0cacb289a48a271e61a51641230e2081800 >>> (6*j)) % 64
def pdRep (j : Nat) := pdCode j % 32
def pdMirror (j : Nat) : Bool := pdCode j / 32 == 1
def pdDomain (j : Nat) : Sig :=
  if pdMirror j then movedWord pdSym (pdDomainBase (pdRep j)) else pdDomainBase (pdRep j)
def pdMoves (j : Nat) : List Move :=
  pdMap (pdRep j) ++ if pdMirror j then pdSym else []
def pdCutBound (j : Nat) := pdBound (pdRep j)
noncomputable def pdCheck (j : Nat) : Bool :=
  partialMapCheck (pdMoves j) cfGlobalRoots cfGlobalTarget
    (pdRoots (pdRep j)) (pdTarget (pdRep j)) (pdDomain j)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pdChecks : (List.range 56).all pdCheck = true := by decide +kernel

def PartialBounds : Prop := ∀ j : Fin 32, Lower true (pdRoots j) (pdTarget j) (pdBound j)

theorem pdSlice (low : PartialBounds) (j : Nat) (hj : j < 56) :
    Slice true cfGlobalRoots cfGlobalTarget (pdDomain j) (pdCutBound j) := by
  have hc := List.all_eq_true.mp pdChecks j (List.mem_range.mpr hj)
  have hr : pdRep j < 32 := Nat.mod_lt _ (by decide)
  exact partialMapSlice hc (low ⟨pdRep j,hr⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pdBounds : PartialBounds := by
  intro j
  fin_cases j
  · exact por101Low
  · exact por112Low
  · exact por102Low
  · exact por114Low
  · exact por104Low
  · exact por105Low
  · exact por115Low
  · exact pan001Low
  · exact pan004Low
  · exact pan005Low
  · exact pna045Low
  · exact p10an002Low
  · exact p10an003Low
  · exact p10an012Low
  · exact p10an014Low
  · exact p10an023Low
  · exact p10an045Low
  · exact p10and001Low
  · exact p10and002Low
  · exact p10and003Low
  · exact p10and004Low
  · exact p10and005Low
  · exact p10and012Low
  · exact p10and014Low
  · exact p10and015Low
  · exact p10and045Low
  · exact p10na004Low
  · exact p10na005Low
  · exact p10na014Low
  · exact p10na015Low
  · exact p10or103Low
  · exact p10or145Low
def pdSelectedCheck (j : Nat) : Bool :=
  decide (pdDomain j = repeatWord (selectedCut (j+212)).1 ∧
    pdCutBound j = (selectedCut (j+212)).2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma pdSelectedChecks : (List.range 56).all pdSelectedCheck = true := by decide +kernel
lemma globalPartialSlices (j : Nat) (lo : 212 ≤ j) (hi : j < 268) :
    Slice true (roots gbAtlas) (target gbAtlas)
      (repeatWord (selectedCut j).1) (selectedCut j).2 := by
  have h := pdSlice pdBounds (j-212) (by omega)
  have m := List.all_eq_true.mp pdSelectedChecks (j-212) (List.mem_range.mpr (by omega))
  simp only [pdSelectedCheck,decide_eq_true_eq] at m
  have eq : j-212+212=j := by omega
  rw [eq] at m
  rw [m.1,m.2] at h
  rw [symWeakFixedRoots,symWeakFixedTarget]
  exact h
noncomputable abbrev gbStaticCheck (k : Nat) : Nat → Bool :=
  sigmaDynamicCheckRow mainStaticPools gbAtlas k

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb5r0 : CheckedRows (gbStaticCheck 5) 0 3 := by
  decide +kernel
lemma gb5All : CheckedRows (gbStaticCheck 5) 0 3 :=
  gb5r0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb6r0 : CheckedRows (gbStaticCheck 6) 0 48 := by
  apply rowsBlocks (width:=16) (blocks:=3) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb6r48 : CheckedRows (gbStaticCheck 6) 48 4 := by
  decide +kernel
lemma gb6All : CheckedRows (gbStaticCheck 6) 0 52 :=
  (rowsAppend gb6r0 gb6r48)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb7r0 : CheckedRows (gbStaticCheck 7) 0 448 := by
  apply rowsBlocks (width:=16) (blocks:=28) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb7r448 : CheckedRows (gbStaticCheck 7) 448 4 := by
  decide +kernel
lemma gb7All : CheckedRows (gbStaticCheck 7) 0 452 :=
  (rowsAppend gb7r0 gb7r448)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb8r0 : CheckedRows (gbStaticCheck 8) 0 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb8r512 : CheckedRows (gbStaticCheck 8) 512 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb8r1024 : CheckedRows (gbStaticCheck 8) 1024 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb8r1536 : CheckedRows (gbStaticCheck 8) 1536 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb8r2048 : CheckedRows (gbStaticCheck 8) 2048 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb8r2560 : CheckedRows (gbStaticCheck 8) 2560 448 := by
  apply rowsBlocks (width:=16) (blocks:=28) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb8r3008 : CheckedRows (gbStaticCheck 8) 3008 5 := by
  decide +kernel
lemma gb8All : CheckedRows (gbStaticCheck 8) 0 3013 :=
  (rowsAppend (rowsAppend gb8r0 (rowsAppend gb8r512 gb8r1024)) (rowsAppend (rowsAppend gb8r1536 gb8r2048) (rowsAppend gb8r2560 gb8r3008)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb9r0 : CheckedRows (gbStaticCheck 9) 0 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb9r512 : CheckedRows (gbStaticCheck 9) 512 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb9r1024 : CheckedRows (gbStaticCheck 9) 1024 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb9r1536 : CheckedRows (gbStaticCheck 9) 1536 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb9r2048 : CheckedRows (gbStaticCheck 9) 2048 512 := by
  apply rowsBlocks (width:=16) (blocks:=32) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb9r2560 : CheckedRows (gbStaticCheck 9) 2560 192 := by
  apply rowsBlocks (width:=16) (blocks:=12) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb9r2752 : CheckedRows (gbStaticCheck 9) 2752 12 := by
  decide +kernel
lemma gb9All : CheckedRows (gbStaticCheck 9) 0 2764 :=
  (rowsAppend (rowsAppend gb9r0 (rowsAppend gb9r512 gb9r1024)) (rowsAppend (rowsAppend gb9r1536 gb9r2048) (rowsAppend gb9r2560 gb9r2752)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb10r0 : CheckedRows (gbStaticCheck 10) 0 384 := by
  apply rowsBlocks (width:=16) (blocks:=24) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb10r384 : CheckedRows (gbStaticCheck 10) 384 10 := by
  decide +kernel
lemma gb10All : CheckedRows (gbStaticCheck 10) 0 394 :=
  (rowsAppend gb10r0 gb10r384)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb11r0 : CheckedRows (gbStaticCheck 11) 0 16 := by
  apply rowsBlocks (width:=16) (blocks:=1) (by decide)
  intro block
  fin_cases block <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb11r16 : CheckedRows (gbStaticCheck 11) 16 7 := by
  decide +kernel
lemma gb11All : CheckedRows (gbStaticCheck 11) 0 23 :=
  (rowsAppend gb11r0 gb11r16)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma gb12r0 : CheckedRows (gbStaticCheck 12) 0 1 := by
  decide +kernel
lemma gb12All : CheckedRows (gbStaticCheck 12) 0 1 :=
  gb12r0

lemma allgb : ∀ k ≤ 12, ∀ i < count gbAtlas k, gbStaticCheck k i = true :=
  gbChecksFromLevels gb5All gb6All gb7All gb8All gb9All gb10All gb11All gb12All

lemma gbStaticReady
    (slices : ∀ j < 268, Slice true (roots gbAtlas) (target gbAtlas)
      (repeatWord (selectedCut j).1) (selectedCut j).2) :
    DynamicReady mainStaticPools gbAtlas (asRow gbPos) (asRow gbNeg) := by
  apply staticPoolsReady gbAtlasPairs (raw_faithful 63 gbPos gbNeg)
  intro k i hi spec hs
  exact slices spec.1 (mainPoolSpecCut_lt hs)

lemma globalStaticBound
    (slices : ∀ j < 268, Slice true (roots gbAtlas) (target gbAtlas)
      (repeatWord (selectedCut j).1) (selectedCut j).2) :
    Lower true (roots gbAtlas) (target gbAtlas) 13 :=
  symWeakGlobalFromReady (gbStaticReady slices) allgb
open PEqualNP.CircuitLowerBounds
def fullRoots : List Sig := [inputs.getD 0 zero,inputs.getD 1 zero,inputs.getD 2 zero,inputs.getD 3 zero,inputs.getD 4 zero,inputs.getD 5 zero]
def fullWord : Sig := 0xfee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080fee8eac0ece0c080
def posted (x : Fin 6 → Bool) : Bool := Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sample6 (r : Row) (i : Fin 6) := bit r (fullRoots.getD i.val zero)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem table6 : ∀ r, posted (sample6 r) = bit r fullWord := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem raw6 : List.ofFn (fun i : Fin 6 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem eval6 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample6 r) = fullRoots.map (bit r) := by rw [←raw6,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample6 r)).trans (table6 r)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem binaryLower (low : Lower true fullRoots fullWord 13)
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : 13 ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
  unfold PEqualNP.Outside.L_meta_48825.Model.Repr at out
  rw [nrm_id (by decide +kernel : bit 0 fullWord=false)] at out
  obtain ⟨k,S,hk,run,sub⟩ := extractPlan gs fullRoots legal (by simp) pg (out.resolve_right (fun h => h pg))
  rw [nrm_map (by decide +kernel : fullRoots.all plainWord=true)] at sub
  have rr := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplied : supply true (fullRoots.map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q,B,hr,hit,hq⟩ := contraction (observe_proper pg) rr _ Reach.start supplied
  have bound := low q B hr hit
  omega

def mono : List Gate :=
  [⟨.and,[2,4]⟩,⟨.or,[6,0]⟩,⟨.and,[5,7]⟩,⟨.and,[6,0]⟩,
   ⟨.or,[8,3]⟩,⟨.and,[3,8]⟩,⟨.or,[5,10]⟩,⟨.or,[7,12]⟩,
   ⟨.or,[11,9]⟩,⟨.and,[1,13]⟩,⟨.and,[10,4]⟩,⟨.or,[2,16]⟩,
   ⟨.and,[15,17]⟩,⟨.or,[14,18]⟩]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma monoShape : ∀ g ∈ mono,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma monoEvalVec (a b c d e f : Bool) :
    Circuit.eval ⟨mono,19⟩ (List.ofFn ![a,b,c,d,e,f]) = posted ![a,b,c,d,e,f] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma monoEval : ∀ x, Circuit.eval ⟨mono,19⟩ (List.ofFn x) = posted x := by
  intro x
  have hx : x = ![x 0,x 1,x 2,x 3,x 4,x 5] := by
    funext i
    fin_cases i <;> rfl
  simpa only [← hx] using monoEvalVec (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma monoLength : mono.length = 14 := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solve (low : Lower true fullRoots fullWord 13) : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨⟨gs, o⟩, legal, hsize, correct⟩ := hs
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨⟨gs, o⟩, ?_, hsize, correct⟩
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    refine ⟨?_, len⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
    exact op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg)))
  · push Not at clean
    obtain ⟨a, ha, hop⟩ := clean
    have lo := binaryLower low gs o legal (fun x => correct x)
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot, hop] at e
    refine ⟨⟨mono, 19⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = 14 := rfl
    change gs.length ≤ s at hsize
    omega
lemma fullBound : Lower true fullRoots fullWord 13 := by
  have low := globalStaticBound (symWeakSelectedSlices globalPartialSlices)
  change Lower true fullRoots fullWord 13 at low
  exact low
end PEqualNP.Outside.L_meta_48825

theorem PEqualNP.Outside.L_meta_48825 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677312 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_48825.solve PEqualNP.Outside.L_meta_48825.fullBound
