import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129839__k12

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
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
private lemma extract {u target} (gs : List Gate) (w : List Sig)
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
private lemma b_read (i) (w : List Sig) (j : Nat) :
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
  simp only [b_read]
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
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
abbrev Row := Fin 64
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨63, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x0000a0f00000a0f0
def w1 : Nat := 0x0000aaaa0000aaaa
def w2 : Nat := 0x0000f0f00000f0f0
def w3 : Nat := 0x0000f5f00000f5f0
def w4 : Nat := 0x0000fcfc0000fcfc
def w5 : Nat := 0x0000ff000000ff00
def w6 : Nat := 0x0000ffaa0000ffaa
def w7 : Nat := 0x0000fff00000fff0
def w8 : Nat := 0x00aa00aa00aa00aa
def w9 : Nat := 0x00aaaaaa00aaaaaa
def w10 : Nat := 0x00cc00cc00cc00cc
def w11 : Nat := 0x00f000f000f000f0
def w12 : Nat := 0x00f0f0f000f0f0f0
def w13 : Nat := 0x00fc00fc00fc00fc
def w14 : Nat := 0x00ff000000ff0000
def w15 : Nat := 0x00ff00f000ff00f0
def w16 : Nat := 0x00fff0f000fff0f0
def w17 : Nat := 0x0303030003030300
def w18 : Nat := 0x0a0a0a0a0a0a0a0a
def w19 : Nat := 0x0c0c0c0c0c0c0c0c
def w20 : Nat := 0x0f000f000f000f00
def w21 : Nat := 0x0f0a0f0a0f0a0f0a
def w22 : Nat := 0x0f0f00000f0f0000
def w23 : Nat := 0x0f0f0f000f0f0f00
def w24 : Nat := 0x3322332233223322
def w25 : Nat := 0x3333030033330300
def w26 : Nat := 0x3333330033333300
def w27 : Nat := 0x4444444444444444
def w28 : Nat := 0x5050505050505050
def w29 : Nat := 0x5050f0f05050f0f0
def w30 : Nat := 0x5454545454545454
def w31 : Nat := 0x5454fcfc5454fcfc
def w32 : Nat := 0x5500550055005500
def w33 : Nat := 0x5500f5f05500f5f0
def w34 : Nat := 0x5500ff005500ff00
def w35 : Nat := 0x5555000055550000
def w36 : Nat := 0x5555505055555050
def w37 : Nat := 0x5555550055555500
def w38 : Nat := 0x5555f0f05555f0f0
def w39 : Nat := 0x5700570057005700
def w40 : Nat := 0x5757570057575700
def w41 : Nat := 0x5f005f005f005f00
def w42 : Nat := 0x8888888888888888
def w43 : Nat := 0xa0a0a0a0a0a0a0a0
def w44 : Nat := 0xa0a0f0f0a0a0f0f0
def w45 : Nat := 0xa0aaa0aaa0aaa0aa
def w46 : Nat := 0xa0f0a0f0a0f0a0f0
def w47 : Nat := 0xa8a8a8a8a8a8a8a8
def w48 : Nat := 0xaa00aa00aa00aa00
def w49 : Nat := 0xaaaa0000aaaa0000
def w50 : Nat := 0xaaaaa0a0aaaaa0a0
def w51 : Nat := 0xaaaaaa00aaaaaa00
def w52 : Nat := 0xaaaaaaaaaaaaaaaa
def w53 : Nat := 0xaaff0000aaff0000
def w54 : Nat := 0xaaffa0f0aaffa0f0
def w55 : Nat := 0xabab0000abab0000
def w56 : Nat := 0xafaaafaaafaaafaa
def w57 : Nat := 0xafaf0000afaf0000
def w58 : Nat := 0xcccccccccccccccc
def w59 : Nat := 0xccccfcfcccccfcfc
def w60 : Nat := 0xccfcccfcccfcccfc
def w61 : Nat := 0xf000f000f000f000
def w62 : Nat := 0xf000f0f0f000f0f0
def w63 : Nat := 0xf0a0f0a0f0a0f0a0
def w64 : Nat := 0xf0f00000f0f00000
def w65 : Nat := 0xf0f05050f0f05050
def w66 : Nat := 0xf0f0f000f0f0f000
def w67 : Nat := 0xf0f0f0f0f0f0f0f0
def w68 : Nat := 0xf0ff0000f0ff0000
def w69 : Nat := 0xf0fff0f0f0fff0f0
def w70 : Nat := 0xf3f3f3f0f3f3f3f0
def w71 : Nat := 0xf5f0f5f0f5f0f5f0
def w72 : Nat := 0xf5f5f0f0f5f5f0f0
def w73 : Nat := 0xfafaf0f0fafaf0f0
def w74 : Nat := 0xfafafafafafafafa
def w75 : Nat := 0xfc00fc00fc00fc00
def w76 : Nat := 0xfca8fc00fca8fc00
def w77 : Nat := 0xfca8fca8fca8fca8
def w78 : Nat := 0xfcfc0000fcfc0000
def w79 : Nat := 0xfcfc5454fcfc5454
def w80 : Nat := 0xfcfcfc00fcfcfc00
def w81 : Nat := 0xfcfcfcccfcfcfccc
def w82 : Nat := 0xfcfcfcfcfcfcfcfc
def w83 : Nat := 0xff000000ff000000
def w84 : Nat := 0xff000f00ff000f00
def w85 : Nat := 0xff00f000ff00f000
def w86 : Nat := 0xff00ff00ff00ff00
def w87 : Nat := 0xff00ffaaff00ffaa
def w88 : Nat := 0xff00fff0ff00fff0
def w89 : Nat := 0xff0aff0aff0aff0a
def w90 : Nat := 0xff0fff00ff0fff00
def w91 : Nat := 0xffa0ffa0ffa0ffa0
def w92 : Nat := 0xffa8ffa8ffa8ffa8
def w93 : Nat := 0xffaa5500ffaa5500
def w94 : Nat := 0xffaaaaaaffaaaaaa
def w95 : Nat := 0xffaaafaaffaaafaa
def w96 : Nat := 0xffaaff00ffaaff00
def w97 : Nat := 0xffaaffaaffaaffaa
def w98 : Nat := 0xfff0f0f0fff0f0f0
def w99 : Nat := 0xfff0ff00fff0ff00
def w100 : Nat := 0xfff0fff0fff0fff0
def w101 : Nat := 0xffff0000ffff0000
def w102 : Nat := 0xffff00f0ffff00f0
def w103 : Nat := 0xffff0f00ffff0f00
def w104 : Nat := 0xffff5050ffff5050
def w105 : Nat := 0xffff5454ffff5454
def w106 : Nat := 0xffff5500ffff5500
def w107 : Nat := 0xffffa0f0ffffa0f0
def w108 : Nat := 0xffffaaaaffffaaaa
def w109 : Nat := 0xfffff000fffff000
def w110 : Nat := 0xfffff0f0fffff0f0
def w111 : Nat := 0xfffff5f0fffff5f0
def w112 : Nat := 0xfffffc00fffffc00
def w113 : Nat := 0xffffff00ffffff00
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by simp [s0_Z]
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (1,3))) (RN (RL (2,0)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w52,w58],[1,2,3,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x7676767676767676
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x0f0f0f0f0f0f0f0f,3,[0,1]) := mkSlice (w := 0) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x5e5e5e5e5e5e5e5e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x3333333333333333,3,[0,2]) := mkSlice (w := 0) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0x7474747474747474
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by simp [s3_Z]
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,8,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,0)) (RL (4,1))) (RN (RL (4,7)) (RL (5,3)))) (RN (RN (RL (2,1)) (RL (2,7))) (RN (RL (2,3)) (RL (4,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w52,w58,w67],[1,2,3,4,5,6,7,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0xe4e4e4e4e4e4e4e4
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by simp [s4_Z]
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,7,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (5,4)) (RL (2,4)))) (RN (RN (RL (2,1)) (RL (5,0))) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0 : List StP := [([w52,w58,w67],[1,2,3,4,5,6,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_G2x0_ok : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
noncomputable def s4_D2 : BTree StP := (BL s4_G2x0)
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_G2x0_ok)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 0 rfl
def s5_T : Nat := 0x7c7c7c7c7c7c7c7c
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[1,2]) := mkSlice (w := 1) s5_B s0_B s0_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x1c1c1c1c1c1c1c1c
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x5555555555555555,3,[1,2]) := mkSlice (w := 0) s6_B s0_B s0_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0xe2e2e2e2e2e2e2e2
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by simp [s7_Z]
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,8,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (5,0))) (RN (RL (6,4)) (RL (5,3)))) (RN (RN (RL (1,2)) (RL (1,3))) (RN (RL (1,4)) (RL (6,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0 : List StP := [([w52,w58,w67],[1,2,3,4,5,6,7,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_G2x0_ok : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
noncomputable def s7_D2 : BTree StP := (BL s7_G2x0)
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_G2x0_ok)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 0 rfl
def s8_T : Nat := 0x5c5c5c5c5c5c5c5c
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ q ∈ s8_Z, SliceN true s8_R s8_T q := by simp [s8_Z]
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (3,0)) (RL (3,5)))) (RN (RN (RL (2,1)) (RL (2,7))) (RL (4,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s8_D1 : BTree StP := BL []
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := levelEmpty
noncomputable def s8_G2x0 : List StP := [([w52,w58,w67],[1,2,3,4,5,6,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_G2x0_ok : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
noncomputable def s8_D2 : BTree StP := (BL s8_G2x0)
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_G2x0_ok)
theorem s8_L : LowN true s8_R s8_T 3 := lowSearchT s8_B s8_I2 0 rfl
def s9_T : Nat := 0xbcbcbcbcbcbcbcbc
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x5555555555555555,3,[1,2]) := mkSlice (w := 0) s9_B s0_B s0_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x1f1c1f1c1f1c1f1c
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x5555555555555555,4,[1,2,3]) := mkSlice (w := 0) s10_B s1_B s1_L rfl
theorem s10_L : LowN true s10_R s10_T 5 := lowProjected (k := 4) s10_B s10_slice (by decide)
def s11_T : Nat := 0x11dc11dc11dc11dc
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x5555555555555555,4,[1,2,3]) := mkSlice (w := 0) s11_B s2_B s2_L rfl
theorem s11_L : LowN true s11_R s11_T 5 := lowProjected (k := 4) s11_B s11_slice (by decide)
def s12_T : Nat := 0x37bc37bc37bc37bc
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x5555555555555555,4,[1,2,3]),(0xaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x0f0f0f0f0f0f0f0f,4,[0,1,3]),(0x00ff00ff00ff00ff,4,[0,1,2]),(0xcccccccccccccccc,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s12_B s1_B s1_L rfl,mkSlice (w := 1) s12_B s2_B s2_L rfl,mkSlice (w := 0) s12_B s5_B s5_L rfl,mkSlice (w := 0) s12_B s9_B s9_L rfl,phaseSlice (w := 2) (flip := true) s4_B s4_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (3,[(3,0,1)]))) (RN (RL (2,[(0,0,1)])) (RL (0,[(1,1,2)])))) (RN (RN (RL (2,[])) (RL (0,[(1,0,2)]))) (RL (3,[(0,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(1,0,1)]))) (RL (4,[]))) (RN (RN (RL (3,[])) (RL (1,[(1,1,2)]))) (RL (2,[(3,0,1)])))))
def s12_t : Tabs := (13,42,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (13,11))) (RL (4,14))) (RN (RN (RL (5,1)) (RL (5,11))) (RL (8,11)))) (RN (RN (RN (RL (3,0)) (RL (12,6))) (RL (2,14))) (RN (RL (2,11)) (RL (7,0))))) (RN (RN (RN (RN (RL (7,6)) (RL (4,1))) (RL (10,14))) (RN (RL (8,0)) (RL (2,15)))) (RN (RN (RN (RL (10,11)) (RL (5,14))) (RL (12,15))) (RN (RL (4,6)) (RL (5,6)))))) (RN (RN (RN (RN (RN (RL (2,1)) (RL (8,1))) (RL (7,11))) (RN (RN (RL (5,0)) (RL (10,0))) (RL (7,14)))) (RN (RN (RN (RL (2,6)) (RL (9,1))) (RL (12,14))) (RN (RL (4,0)) (RL (8,15))))) (RN (RN (RN (RN (RL (3,1)) (RL (7,1))) (RL (7,15))) (RN (RL (3,11)) (RL (4,15)))) (RN (RN (RN (RL (3,6)) (RL (9,0))) (RL (8,14))) (RN (RL (9,11)) (RL (13,15))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([0x7770777077707770,w58,w67,w86],[1,15,7,3,6,13,17,18,27]),([0xbbb0bbb0bbb0bbb0,w58,w67,w86],[1,15,25,6,3,14,26,13,30,20,28,18,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
noncomputable def s12_G4x0 : List StP := [([w19,w42,w58,w67,w86],[3,7,1,6,20,12,23,14,13,15,24,17]),([w10,w42,w58,w67,w86],[7,3,1,14,6,12,25,8,11,22,17,19]),([w42,w58,w67,w86,w100],[5,7,3,26,43,1,15,20,17,18,19,6,12,0]),([w19,w27,w58,w67,w86],[3,7,5,6,20,12,15,14,13,23,29,11,28]),([w10,w27,w58,w67,w86],[7,3,5,14,6,12,22,8,11,25,28,19]),([w27,w58,w67,w86,w100],[1,7,3,26,44,5,19,30,20,28,25,18,6,12,0]),([w13,w52,w58,w67,w86],[7,3,16,15,1,19,6,14,12,31,25,8,34,11]),([w52,w58,w67,w86,0xff0cff0cff0cff0c],[15,31,25,14,35,10,3,12,13,7,36,16,1,19,21,6,20]),([0x000c000c000c000c,w52,w58,w67,w86],[3,44,43,1,6,12,15,31,25,14,35,10,26,11,36,20,17,18]),([w19,w52,w58,w86,w100],[3,7,1,20,19,18,6,14,46,15,31,30,26,35,10,17,36,12]),([0x0f0c0f0c0f0c0f0c,w52,w58,w67,w86],[3,7,15,16,1,6,20,12,31,25,14,35,10,13,36,17]),([w52,w58,w67,0xf0fcf0fcf0fcf0fc,w86],[15,31,25,6,8,7,3,26,11,16,1,20,17,14,21,12]),([w10,w52,w58,w67,w100],[7,3,26,1,19,20,18,12,45,17,39,28,11,40,41,24,42,6]),([0xaaa0aaa0aaa0aaa0,w58,w67,w86,w100],[1,31,25,7,3,26,44,15,20,17,18,19,6,11]),([0x5550555055505550,w58,w67,w86,w100],[1,15,7,3,26,43,20,17,18,19,10,13]),([w52,0xccc0ccc0ccc0ccc0,w58,w67,w86],[43,3,44,1,2,5,14,35,10,26,11,15,19,6,20,12,18])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_G4x0_ok : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
noncomputable def s12_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s12_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I3 s12_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s12_G5x0 : List StP := [([w42,w58,w67,w86],[5,44,43,6,7,8,3,11,12,13,1,14,47,15,48,49,22,17,18,19,20,21,0]),([w27,w58,w67,w86],[1,43,14,7,44,6,3,8,13,12,5,50,23,48,11,51,25,28,18,19,20,21,0]),([w52,w58,w67,w82,w86],[15,48,31,3,32,23,6,7,8,52,43,44,11,12,13,33,45,1,22,17,14,18,19,20,21,46,0]),([w19,w52,w58,w67,w86],[3,43,7,44,1,45,6,48,20,46,12,15,31,32,23,14,35,9,10,11,13,36,22,17,0]),([w52,w58,w67,w86,0xffccffccffccffcc],[22,48,3,16,25,6,7,8,9,10,53,12,13,43,44,14,37,46,1,18,19,20,21,45,11,0]),([w10,w52,w58,w67,w86],[7,43,3,44,1,46,14,45,6,12,48,22,16,25,8,9,10,11,34,38,17,19,0]),([w52,w58,w67,w86,w100],[1,2,3,4,5,7,19,54,55,26,20,43,44,45,15,46,16,17,48,18,6,12,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_G5x0_ok : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
noncomputable def s12_D5 : BTree StP := (BL s12_G5x0)
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_G5x0_ok)
noncomputable def s12_G6x0 : List StP := [([w52,w58,w67,w86],[1,43,2,3,4,44,5,6,7,8,9,10,11,12,13,14,45,15,46,16,17,18,19,20,21,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_G6x0_ok : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
noncomputable def s12_D6 : BTree StP := (BL s12_G6x0)
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LL s12_B s12_W s12_I5 s12_G6x0_ok)
theorem s12_L : LowN true s12_R s12_T 7 := lowSearchT s12_B s12_I6 0 rfl
def s13_T : Nat := 0x058c058c058c058c
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x0f0f0f0f0f0f0f0f,3,[0,1,3]),(0xcccccccccccccccc,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s8_B s8_L rfl,phaseSlice (w := 2) (flip := true) s4_B s4_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s13_t : Tabs := (2,21,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (7,11))) (RL (8,0))) (RN (RN (RL (3,1)) (RL (8,4))) (RL (2,4)))) (RN (RN (RN (RL (2,1)) (RL (2,14))) (RL (2,11))) (RN (RL (2,6)) (RL (7,1))))) (RN (RN (RN (RN (RL (8,9)) (RL (7,15))) (RL (3,11))) (RN (RL (3,0)) (RL (7,5)))) (RN (RN (RN (RL (7,6)) (RL (8,1))) (RL (8,12))) (RN (RL (3,6)) (RL (3,9)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP := [([w52,w58,w74,w86],[1,5,2,8,10,9,13,16,7,19]),([w10,w52,w67,w86],[1,3,6,13,15,16,7,8,2,4,20,9,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_G3x0_ok : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_G3x0_ok)
noncomputable def s13_G4x0 : List StP := [([w52,w58,w67,w86],[1,2,3,4,5,6,7,8,22,9,10,11,12,13,14,15,16,23,17,18,19,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 0 rfl
def s14_T : Nat := 0x3730373037303730
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x5555555555555555,3,[1,2,3]) := mkSlice (w := 0) s14_B s3_B s3_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0x57f057f057f057f0
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3]) := mkSlice (w := 1) s15_B s6_B s6_L rfl
theorem s15_L : LowN true s15_R s15_T 5 := lowProjected (k := 4) s15_B s15_slice (by decide)
def s16_T : Nat := 0xfc5cfc5cfc5cfc5c
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3]) := mkSlice (w := 1) s16_B s7_B s7_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0xa3f0a3f0a3f0a3f0
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,0,8)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x5555555555555555,4,[1,2,3]) := mkSlice (w := 0) s17_B s6_B s6_L rfl
theorem s17_L : LowN true s17_R s17_T 5 := lowProjected (k := 4) s17_B s17_slice (by decide)
def s18_T : Nat := 0x0357a3f00357a3f0
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x3333333333333333,7,[0,2,3,4]),(0xcccccccccccccccc,5,[0,2,3,4]),(0x0505050505050505,3,[1,3,4]),(0x5555555555555555,5,[1,2,3,4]),(0x00cc00cc00cc00cc,3,[0,2,4]),(0x0000555500005555,4,[1,2,3]),(0xc0c0c0c0c0c0c0c0,3,[0,3,4]),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4]),(0x00ff00ff00ff00ff,5,[0,1,2,4]),(0x00aa00aa00aa00aa,4,[1,2,4]),(0x0000333300003333,4,[0,2,3]),(0x0000ffff0000ffff,5,[0,1,2,3]),(0x0f0f0f0f0f0f0f0f,4,[0,1,3,4]),(0x0033003300330033,4,[0,2,4]),(0x1111111111111111,4,[2,3,4]),(0xff00ff00ff00ff00,4,[0,1,2,4]),(0xaa00aa00aa00aa00,3,[1,2,4]),(0x2222222222222222,4,[2,3,4]),(0x0000ff000000ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s18_B s12_B s12_L rfl,mkSlice (w := 2) s18_B s13_B s13_L rfl,mkSlice (w := 0) s18_B s3_B s3_L rfl,mkSlice (w := 0) s18_B s10_B s10_L rfl,mkSlice (w := 2) s18_B s8_B s8_L rfl,mkSlice (w := 0) s18_B s6_B s6_L rfl,phaseSlice (w := 6) (flip := true) s4_B s4_L rfl,mkSlice (w := 1) s18_B s11_B s11_L rfl,mkSlice (w := 0) s18_B s15_B s15_L rfl,mkSlice (w := 1) s18_B s6_B s6_L rfl,mkSlice (w := 0) s18_B s9_B s9_L rfl,mkSlice (w := 0) s18_B s17_B s17_L rfl,mkSlice (w := 0) s18_B s14_B s14_L rfl,mkSlice (w := 0) s18_B s5_B s5_L rfl,mkSlice (w := 0) s18_B s1_B s1_L rfl,phaseSlice (w := 8) (flip := true) s16_B s16_L rfl,phaseSlice (w := 9) (flip := true) s7_B s7_L rfl,mkSlice (w := 1) s18_B s2_B s2_L rfl,phaseSlice (w := 8) (flip := true) s8_B s8_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,1,2),(3,1,2)]))) (RL (0,[(2,1,2),(3,4,0)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,2,3),(1,4,0)])))) (RN (RN (RL (0,[(3,0,1),(0,1,2)])) (RL (0,[(0,0,1),(0,4,2)]))) (RN (RL (0,[(3,0,1),(3,4,3)])) (RL (0,[(1,0,1),(0,4,3)]))))) (RN (RN (RN (RN (RL (3,[(1,0,1),(1,1,3)])) (RL (0,[(0,1,3),(1,1,3)]))) (RL (0,[(2,0,3),(3,4,1)]))) (RN (RL (0,[(1,0,3)])) (RL (0,[(3,0,2),(3,4,1)])))) (RN (RN (RL (12,[])) (RL (0,[(1,0,2),(0,0,1)]))) (RN (RL (5,[])) (RL (0,[(1,2,3),(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(3,1,2),(2,1,2)]))) (RL (0,[(2,0,1),(3,0,1)]))) (RN (RL (0,[(2,0,3)])) (RL (14,[(1,1,2)])))) (RN (RN (RL (0,[(1,1,3),(2,4,0)])) (RL (18,[]))) (RN (RL (0,[(0,2,3),(1,4,0)])) (RL (0,[(1,2,3),(2,0,3)]))))) (RN (RN (RN (RN (RL (1,[(2,1,3)])) (RL (0,[(2,1,2),(3,4,3)]))) (RL (0,[(0,0,3),(1,4,2),(3,0,1)]))) (RN (RL (0,[(3,1,2),(3,4,0)])) (RL (0,[(3,0,2),(1,2,3)])))) (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(0,1,2),(1,4,0)]))) (RN (RL (11,[(0,0,2)])) (RL (0,[(1,1,3),(0,4,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(3,0,1)])) (RL (0,[(2,2,3),(1,4,1)]))) (RL (0,[(1,0,1),(1,4,2)]))) (RN (RL (7,[(2,0,1)])) (RL (0,[(2,0,2),(2,4,3)])))) (RN (RN (RL (0,[(2,1,3)])) (RL (8,[(2,0,1)]))) (RN (RL (0,[(3,2,3),(2,1,3)])) (RL (0,[(1,0,2),(3,4,3)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1),(0,1,3)])) (RL (0,[(2,1,3),(3,1,3)]))) (RL (8,[(0,0,3)]))) (RN (RL (0,[(3,1,2)])) (RL (0,[(1,2,3),(0,4,0),(3,0,2)])))) (RN (RN (RL (10,[(0,0,1)])) (RL (0,[(1,1,2),(3,0,2)]))) (RN (RL (0,[(1,0,1),(0,0,1)])) (RL (0,[(2,0,1),(3,4,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(2,1,3),(3,4,2)]))) (RL (0,[(3,0,1),(1,4,3),(0,0,3)]))) (RN (RL (3,[(2,0,1)])) (RL (0,[(2,0,1),(3,4,2)])))) (RN (RN (RL (0,[(2,1,3),(1,1,3)])) (RL (0,[(2,0,3),(1,0,2),(1,2,3)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(0,1,3),(3,4,0)]))))) (RN (RN (RN (RN (RL (0,[(3,0,1),(0,1,3)])) (RL (11,[(0,0,3)]))) (RL (0,[(2,0,1),(0,4,2)]))) (RN (RL (0,[(3,1,3)])) (RL (11,[(3,1,3)])))) (RN (RN (RL (0,[(1,0,2),(0,4,1)])) (RL (0,[(1,2,3),(1,0,2)]))) (RN (RL (0,[(1,0,1),(2,4,3)])) (RL (0,[(0,1,2),(1,1,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(0,0,1)])) (RL (0,[(1,1,3),(2,4,2)]))) (RL (0,[(2,0,1),(1,4,2)]))) (RN (RL (0,[(0,0,3),(1,4,2)])) (RL (0,[(1,0,2),(2,4,3)])))) (RN (RN (RL (11,[(1,1,2)])) (RL (17,[]))) (RN (RL (0,[(1,2,3),(0,4,1)])) (RL (0,[(2,0,2),(0,4,3)]))))) (RN (RN (RN (RN (RL (1,[(1,1,3)])) (RL (0,[(0,1,3),(1,2,3)]))) (RL (0,[(0,0,3),(3,0,1)]))) (RN (RL (0,[(3,0,3),(3,4,1)])) (RL (0,[(3,0,2),(3,0,3)])))) (RN (RN (RL (0,[(1,2,3),(0,1,3)])) (RL (0,[(0,0,1),(2,0,2)]))) (RN (RL (11,[])) (RL (0,[(2,0,3),(3,2,3)])))))) (RN (RN (RN (RN (RN (RL (8,[(1,1,2),(0,4,0)])) (RL (9,[(3,0,2)]))) (RL (3,[(1,1,3)]))) (RN (RL (0,[(0,0,3)])) (RL (0,[(1,1,2),(2,4,0)])))) (RN (RN (RL (0,[(1,1,3),(2,1,3)])) (RL (11,[(3,0,3)]))) (RN (RL (0,[(0,1,2),(0,4,3)])) (RL (0,[(0,0,3),(3,2,3)]))))) (RN (RN (RN (RN (RL (9,[(1,0,1)])) (RL (0,[(3,1,2),(0,4,3)]))) (RL (7,[(1,1,2)]))) (RN (RL (0,[(3,1,2),(3,4,3)])) (RL (11,[(3,1,3),(3,0,3)])))) (RN (RN (RL (0,[(1,0,2),(3,0,1)])) (RL (0,[(1,2,3),(3,0,2)]))) (RN (RL (0,[(2,1,3),(1,4,0)])) (RL (0,[(0,1,2),(2,4,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,1,2),(1,4,3)]))) (RL (0,[(3,0,1),(1,0,1)]))) (RN (RL (0,[(3,0,2),(3,4,3)])) (RL (0,[(1,2,3),(2,4,0),(0,0,3)])))) (RN (RN (RL (3,[(1,1,3),(1,0,1)])) (RL (0,[(1,0,2),(1,0,3)]))) (RN (RL (0,[(2,2,3)])) (RL (0,[(0,0,3),(1,1,3)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1),(1,1,3)])) (RL (0,[(3,1,3),(0,1,3)]))) (RL (0,[(3,0,1),(0,0,3)]))) (RN (RL (13,[])) (RL (0,[(3,0,2),(1,1,2)])))) (RN (RN (RL (11,[(2,1,2)])) (RL (0,[(1,1,2),(1,0,2)]))) (RN (RL (0,[(0,0,1),(1,0,1)])) (RL (0,[(0,1,2),(1,4,3)])))))) (RN (RN (RN (RN (RN (RL (1,[(3,0,2)])) (RL (0,[(1,1,2),(0,4,3)]))) (RL (16,[]))) (RN (RL (0,[(0,0,3),(3,4,1)])) (RL (0,[(0,0,2),(2,4,3)])))) (RN (RN (RL (0,[(0,1,2)])) (RL (15,[(2,0,3)]))) (RN (RL (7,[])) (RL (0,[(2,0,3),(1,1,3)]))))) (RN (RN (RN (RN (RL (0,[(3,0,1),(1,1,3)])) (RL (0,[(0,1,3),(3,4,2)]))) (RL (0,[(1,0,1),(3,4,2)]))) (RN (RL (0,[(3,2,3),(1,4,1)])) (RL (0,[(0,0,3),(1,4,1)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (7,[(1,2,3),(2,4,0)]))) (RN (RL (0,[(2,0,1),(2,4,3)])) (RL (0,[(0,1,2),(3,1,2)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2),(1,4,3)]))) (RL (0,[(0,0,1),(2,4,2)]))) (RN (RL (0,[(1,0,2)])) (RL (0,[(3,0,2),(2,4,3)])))) (RN (RN (RL (0,[(3,0,1),(0,0,1)])) (RL (0,[(3,0,1),(3,4,2)]))) (RN (RL (0,[(3,2,3),(3,4,1)])) (RL (0,[(1,0,1),(3,4,3)]))))) (RN (RN (RN (RN (RL (0,[(1,1,3),(0,0,1)])) (RL (0,[(0,1,3),(3,1,3)]))) (RL (0,[(0,0,1),(2,4,3)]))) (RN (RL (0,[(3,0,1),(0,4,3)])) (RL (0,[(0,0,3),(0,0,2)])))) (RN (RN (RL (0,[(0,1,3)])) (RL (0,[(0,0,1),(1,0,2)]))) (RN (RL (8,[])) (RL (0,[(2,0,3),(1,2,3)])))))) (RN (RN (RN (RN (RN (RL (7,[(1,0,1)])) (RL (0,[(3,1,2),(0,1,2)]))) (RL (0,[(2,0,1),(0,0,1)]))) (RN (RL (0,[(3,0,3)])) (RL (3,[(3,2,3)])))) (RN (RN (RL (0,[(1,1,3),(0,4,0)])) (RL (0,[(2,0,3),(2,0,2)]))) (RN (RL (0,[(0,2,3),(3,4,0)])) (RL (0,[(0,0,3),(1,2,3)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1),(3,1,2)])) (RL (0,[(0,2,3),(1,4,1)]))) (RL (0,[(0,0,3),(1,4,2),(0,0,1)]))) (RN (RL (0,[(3,1,2),(1,4,3)])) (RL (0,[(3,0,2),(2,2,3)])))) (RN (RN (RL (8,[(1,1,2)])) (RL (0,[(3,0,1),(2,4,2)]))) (RN (RL (14,[])) (RL (0,[(3,1,2),(2,4,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(1,0,1)])) (RL (0,[(2,1,3),(1,4,2)]))) (RL (0,[(2,0,1),(2,4,2)]))) (RN (RL (0,[(3,0,2),(1,4,3)])) (RL (0,[(1,0,2),(1,4,3)])))) (RN (RN (RL (0,[(1,1,3),(2,0,3)])) (RL (5,[(3,0,2)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(2,1,3),(3,4,0)]))))) (RN (RN (RN (RN (RL (5,[(2,0,1)])) (RL (0,[(3,1,3),(2,1,3)]))) (RL (0,[(3,0,1),(3,0,3)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(0,0,3),(1,4,2),(3,0,2)])))) (RN (RN (RL (0,[(3,2,3),(0,1,3)])) (RL (0,[(1,0,2),(1,1,2)]))) (RN (RL (0,[(1,0,1),(3,0,1)])) (RL (0,[(0,0,1),(3,4,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,0,1),(3,4,2)])) (RL (0,[(0,1,3),(1,4,2)]))) (RL (14,[(1,0,2)]))) (RN (RL (0,[(0,0,3),(3,4,2)])) (RL (0,[(2,0,3),(3,4,2)])))) (RN (RN (RL (10,[])) (RL (0,[(2,0,3),(1,2,3),(1,0,2)]))) (RN (RL (0,[(2,1,2),(0,4,3)])) (RL (0,[(3,2,3),(3,4,0)]))))) (RN (RN (RN (RN (RL (10,[(3,0,1)])) (RL (0,[(3,1,3),(3,4,2)]))) (RL (0,[(1,0,1),(0,4,2)]))) (RN (RL (0,[(1,0,2),(2,4,1)])) (RL (7,[(2,2,3)])))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(1,0,2),(2,2,3)]))) (RN (RL (0,[(2,0,3),(1,4,1)])) (RL (0,[(1,1,2),(2,1,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,2),(2,4,3)]))) (RL (15,[]))) (RN (RL (0,[(3,0,1),(0,4,2)])) (RL (0,[(2,0,3),(1,4,2)])))) (RN (RN (RL (0,[(1,1,3)])) (RL (3,[(3,0,2)]))) (RN (RL (0,[(3,1,3),(1,4,2)])) (RL (0,[(1,0,2),(0,4,3)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1),(2,1,3)])) (RL (0,[(0,1,3),(3,2,3)]))) (RL (0,[(0,0,3),(0,0,1)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(3,0,2),(0,0,3)])))) (RN (RN (RL (0,[(2,1,3),(3,2,3)])) (RL (7,[(3,1,2)]))) (RN (RL (3,[])) (RL (0,[(3,0,3),(1,4,1)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,0,1),(1,4,2)])) (RL (8,[(3,1,3)]))) (RL (0,[(1,1,3),(2,4,0),(0,0,3)]))) (RN (RL (0,[(0,0,1),(0,4,3)])) (RL (0,[(3,0,2),(1,4,1)])))) (RN (RN (RL (0,[(1,1,3),(0,1,3)])) (RL (3,[(1,2,3)]))) (RN (RL (8,[(2,1,2)])) (RL (0,[(3,1,3),(3,4,0)]))))) (RN (RN (RN (RN (RL (0,[(3,0,1),(2,1,3)])) (RL (0,[(0,2,3),(3,4,1)]))) (RL (0,[(0,0,2),(1,4,1)]))) (RN (RL (0,[(1,2,3),(2,4,1)])) (RL (0,[(3,1,2),(1,4,3),(3,0,2)])))) (RN (RN (RL (0,[(1,1,2),(0,4,0)])) (RL (0,[(1,0,2),(1,2,3)]))) (RN (RL (0,[(3,0,1),(2,4,3)])) (RL (0,[(1,1,2),(0,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[(1,0,1)])) (RL (0,[(2,2,3),(3,4,1)]))) (RL (11,[(3,0,2)]))) (RN (RL (0,[(1,2,3),(2,4,0)])) (RL (0,[(3,0,2),(1,4,3),(0,0,3)])))) (RN (RN (RL (0,[(1,1,3),(0,0,3)])) (RL (0,[(2,0,3),(1,0,2)]))) (RN (RL (0,[(3,2,3)])) (RL (0,[(0,0,3),(3,1,3)]))))) (RN (RN (RN (RN (RL (0,[(2,1,3),(3,0,1)])) (RL (8,[(3,0,3)]))) (RL (7,[(1,2,3)]))) (RN (RL (0,[(3,1,2),(1,4,0)])) (RL (0,[(3,0,2),(3,1,2)])))) (RN (RN (RL (0,[(2,1,3),(1,2,3)])) (RL (0,[(1,0,2),(3,1,2)]))) (RN (RL (0,[(0,0,1),(2,0,1)])) (RL (0,[(2,1,2),(2,4,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,1,3),(3,0,1)])) (RL (0,[(1,1,2),(3,4,3)]))) (RL (3,[(3,1,3)]))) (RN (RL (0,[(1,2,3),(0,4,0)])) (RL (0,[(2,1,2),(1,4,0)])))) (RN (RN (RL (0,[(1,2,3),(2,1,3)])) (RL (0,[(3,0,1),(1,4,3),(1,0,2)]))) (RN (RL (9,[])) (RL (0,[(2,0,3),(3,1,3)]))))) (RN (RN (RN (RN (RL (0,[(2,1,3),(0,0,1)])) (RL (0,[(0,1,2),(3,4,3)]))) (RL (0,[(0,0,2),(3,4,1)]))) (RN (RL (0,[(3,0,1),(1,4,3)])) (RL (0,[(2,0,1),(0,4,3)])))) (RN (RN (RL (0,[(3,0,2)])) (RL (0,[(3,1,2),(1,4,3),(1,0,2)]))) (RN (RL (0,[(1,0,1),(1,4,3)])) (RL (0,[(2,1,2),(1,1,2)]))))))))))
def s18_t : Tabs := (288,162,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (8,10)) (RL (6,19))) (RL (5,11))) (RN (RN (RL (13,21)) (RL (18,1))) (RL (25,29)))) (RN (RN (RN (RL (5,21)) (RL (9,21))) (RL (8,2))) (RN (RL (8,27)) (RL (9,29))))) (RN (RN (RN (RN (RL (4,1)) (RL (4,30))) (RL (5,27))) (RN (RL (13,11)) (RL (24,28)))) (RN (RN (RN (RL (4,14)) (RL (22,26))) (RL (17,2))) (RN (RL (16,3)) (RL (15,12)))))) (RN (RN (RN (RN (RN (RL (9,11)) (RL (15,21))) (RL (4,29))) (RN (RL (4,3)) (RL (20,12)))) (RN (RN (RN (RL (6,0)) (RL (15,29))) (RL (17,3))) (RN (RL (13,19)) (RL (9,12))))) (RN (RN (RN (RN (RL (5,12)) (RL (6,10))) (RL (5,10))) (RN (RL (16,2)) (RL (9,26)))) (RN (RN (RN (RL (8,0)) (RL (13,30))) (RL (13,26))) (RN (RL (18,11)) (RL (7,12))))))) (RN (RN (RN (RN (RN (RN (RL (9,10)) (RL (7,19))) (RL (8,19))) (RN (RL (13,29)) (RL (17,26)))) (RN (RN (RN (RL (4,2)) (RL (6,28))) (RL (9,27))) (RN (RL (20,21)) (RL (6,3))))) (RN (RN (RN (RN (RL (5,0)) (RL (7,10))) (RL (24,29))) (RN (RL (8,26)) (RL (18,28)))) (RN (RN (RN (RL (7,23)) (RL (15,27))) (RL (18,12))) (RN (RL (13,10)) (RL (7,0)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (8,21))) (RL (16,26))) (RN (RL (5,2)) (RL (13,1)))) (RN (RN (RN (RL (6,12)) (RL (13,31))) (RL (17,12))) (RN (RL (4,26)) (RL (9,28))))) (RN (RN (RN (RN (RL (9,0)) (RL (16,28))) (RL (16,21))) (RN (RL (16,19)) (RL (7,1)))) (RN (RN (RN (RL (17,21)) (RL (22,2))) (RL (13,0))) (RN (RL (18,0)) (RL (6,21)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (13,12)) (RL (6,26))) (RL (5,29))) (RN (RN (RL (18,26)) (RL (6,29))) (RL (9,3)))) (RN (RN (RN (RL (4,21)) (RL (20,0))) (RL (17,1))) (RN (RL (18,10)) (RL (13,14))))) (RN (RN (RN (RN (RL (5,1)) (RL (6,11))) (RL (16,11))) (RN (RL (5,19)) (RL (20,10)))) (RN (RN (RN (RL (7,21)) (RL (15,3))) (RL (16,1))) (RN (RL (24,10)) (RL (7,2)))))) (RN (RN (RN (RN (RN (RL (8,11)) (RL (15,23))) (RL (13,3))) (RN (RL (5,3)) (RL (20,19)))) (RN (RN (RN (RL (17,19)) (RL (15,31))) (RL (4,27))) (RN (RL (13,27)) (RL (22,19))))) (RN (RN (RN (RN (RL (9,1)) (RL (7,14))) (RL (24,21))) (RN (RL (18,2)) (RL (7,3)))) (RN (RN (RN (RL (8,12)) (RL (4,31))) (RL (9,19))) (RN (RL (16,10)) (RL (4,23))))))) (RN (RN (RN (RN (RN (RN (RL (15,14)) (RL (15,26))) (RL (13,28))) (RN (RL (4,28)) (RL (20,26)))) (RN (RN (RN (RL (6,2)) (RL (5,31))) (RL (17,0))) (RN (RL (4,19)) (RL (6,1))))) (RN (RN (RN (RN (RL (4,12)) (RL (5,14))) (RL (20,28))) (RN (RL (24,26)) (RL (25,19)))) (RN (RN (RN (RL (5,23)) (RL (22,30))) (RL (16,12))) (RN (RL (4,11)) (RL (15,10)))))) (RN (RN (RN (RN (RN (RL (18,19)) (RL (7,11))) (RL (24,12))) (RN (RL (4,10)) (RL (18,21)))) (RN (RN (RN (RL (6,14)) (RL (25,21))) (RL (8,1))) (RN (RL (18,3)) (RL (8,29))))) (RN (RN (RN (RN (RL (16,0)) (RL (13,23))) (RL (20,2))) (RN (RL (8,3)) (RL (15,11)))) (RN (RN (RN (RL (8,28)) (RL (22,0))) (RL (24,0))) (RN (RL (13,2)) (RL (6,23))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D1 : BTree StP := BL []
theorem s18_I1 : LevelNT true s18_T 1 s18_D1 := levelEmpty
noncomputable def s18_G2x0 : List StP := [([w2,w40,w75],[7,59,29,60,1,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G2x0_ok : K true s18_T s18_t 1 s18_D1 s18_G2x0 = true := rfl
noncomputable def s18_D2 : BTree StP := (BL s18_G2x0)
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := (LL s18_B s18_W s18_I1 s18_G2x0_ok)
noncomputable def s18_G3x0 : List StP := [([w43,w77,w100,w101],[51,38,77,17,16,7,37,47,40,55]),([w40,w67,w75,w101],[7,59,29,1,12,18,67,60,52,33,69,0]),([w1,w67,w77,w113],[7,9,38,1,3,6,13,29,15,10,65,12]),([w67,w82,w96,w106],[7,19,60,15,59,16,1,62,6,3,2,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G3x0_ok : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
noncomputable def s18_G3x1 : List StP := [([w33,w52,w82,w113],[19,37,39,5,7,40,29,1,77,15,14]),([w82,w86,w93,w110],[15,1,87,6,52,19,7,2,12,60,84]),([w1,w77,w86,w110],[52,42,6,13,29,7,9,38,1,12,10,65]),([w49,w54,w82,w86],[84,1,52,47,53,86,19,7,40,29,81,22]),([w2,w82,w95,w113],[7,19,37,39,12,88,215,1,2,13,29]),([w2,w40,w82,w86],[19,59,16,7,60,64,6,1,2,12,62,0]),([w2,w17,w37,w86],[30,7,59,63,60,95,3,1,6,62,15,2,12]),([w2,w47,w75,w113],[7,37,11,41,1,42,29,2,6,48,12,0]),([w2,w52,w77,w113],[7,9,38,10,65,29,1,3,6,13,15,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G3x1_ok : K true s18_T s18_t 2 s18_D2 s18_G3x1 = true := rfl
noncomputable def s18_D3 : BTree StP := (BN (BL s18_G3x0) (BL s18_G3x1))
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LN (LL s18_B s18_W s18_I2 s18_G3x0_ok) (LL s18_B s18_W s18_I2 s18_G3x1_ok))
noncomputable def s18_G4x0 : List StP := [([w47,w67,w77,w92,w101],[7,38,48,173,13,17,16,42,12,1,43,29]),([w47,w67,w77,w86,w101],[7,38,6,13,29,173,2,17,16,65,42,1,12,43,33,66]),([w47,w67,w75,w92,w101],[7,38,13,1,48,47,17,67,65,42,16,12,33,66,29]),([w30,w67,w82,w91,w101],[77,19,37,1,29,12,13,46,17,78,40,38,16,6,49,36]),([w30,w62,w82,w86,w101],[39,19,37,1,29,12,13,2,46,68,11,40,42,16,6,35,49,36]),([w43,w82,w97,w100,w101],[78,51,38,77,17,16,40,1,88,19,7,43,37,29,55,0]),([w43,w67,w77,w86,w101],[38,51,13,29,173,2,17,16,7,37,1,48,12,43,33,66,0]),([w52,w67,w77,w92,w101],[7,9,38,1,13,48,29,15,17,16,42,12,43]),([w1,w67,w77,w86,w101],[7,9,38,1,3,6,13,29,15,17,10,65,16,12,47,18,0]),([w52,w67,w77,w100,w101],[65,77,12,13,6,29,15,17,16,40,7,71,36,0]),([w67,w82,w86,w93,w101],[7,19,60,15,59,8,16,1,22,6,3,45,43,2,12,61,18,0]),([w52,w67,w76,w86,w101],[7,9,11,1,3,6,29,88,15,2,68,16,41,54,12,35,17,33]),([w52,w67,0xfcfc0c00fcfc0c00,w86,w103],[7,9,11,1,3,6,12,13,61,2,90,16,252,103,30,62,17,50,29]),([0x545454fc545454fc,w67,w82,w86,w101],[59,19,41,1,29,12,18,68,2,79,40,54,16,6,35,49,33,36]),([0x5454540054545400,w67,w80,w86,w101],[7,59,8,1,29,2,68,41,6,54,16,47,35,18,33])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x0_ok : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
noncomputable def s18_G4x1 : List StP := [([w47,w67,w80,w86,w101],[7,37,11,1,2,6,29,48,8,68,16,41,54,12,35,17,33]),([w30,w67,w80,w86,w101],[11,19,7,6,2,1,29,81,8,45,68,41,54,16,12,35,17,33]),([0x0302030003020300,w52,w67,w96,w101],[1,6,3,30,29,43,33,7,9,11,12,13,47,2,16,40,103,53,36]),([0xa8a8a8fca8a8a8fc,w67,w82,w86,w101],[8,19,59,6,12,29,2,18,16,30,60,52,1,71,43,33,69]),([0xa8a8a800a8a8a800,w67,w80,w86,w101],[7,41,59,6,29,2,8,68,16,1,54,12,35,43,33]),([w17,w37,w67,w86,w101],[3,1,6,30,71,15,18,43,7,59,8,2,12,60,95,52,33,69,0]),([w52,w67,0xf3f2f3f0f3f2f3f0,w96,w101],[30,117,31,1,6,3,12,13,47,2,33,16,7,71,32,29,43,36])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x1_ok : K true s18_T s18_t 3 s18_D3 s18_G4x1 = true := rfl
noncomputable def s18_G4x2 : List StP := [([w38,w52,w82,w86,w110],[52,42,2,1,72,12,29,19,3,6,13,15,201,84,85,83]),([w30,w67,w82,w96,w101],[39,19,37,1,29,12,13,2,46,33,11,40,53,16,6,67,36]),([w32,w67,w82,w96,w101],[19,59,166,6,1,3,12,2,33,7,60,15,53,16,47,43,18,0]),([w52,w67,w76,w96,w101],[7,9,11,1,3,6,29,88,15,2,33,16,41,53,12,43]),([w52,w67,w75,w78,w113],[7,9,11,1,3,6,2,94,67,29,88,15,41,54,33,43,12,17]),([w51,w67,w80,w86,w101],[7,41,59,1,3,6,29,2,15,68,16,54,12,35,43,33]),([w37,w67,w70,w86,w101],[79,30,117,3,1,6,8,2,12,18,7,31,143,32,71,15,84,33,69])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x2_ok : K true s18_T s18_t 3 s18_D3 s18_G4x2 = true := rfl
noncomputable def s18_G4x3 : List StP := [([w49,w67,w82,w86,w106],[19,102,8,1,22,49,15,18,7,60,59,16,62,6,3,2,12,0]),([w1,w23,w58,w67,w97],[13,88,16,140,125,7,10,61,14,1,63,136,12,29,19,21,23,25]),([w37,w67,w81,w86,w101],[7,59,8,6,1,3,15,2,23,127,19,21,138,129,84,71,18,33,162]),([w30,w67,w82,0xffabff00ffabff00,w101],[39,19,37,1,29,12,13,2,46,33,11,40,53,6,67,36]),([w2,w52,w82,w86,w103],[19,37,39,7,12,70,42,1,3,6,13,61,2,90,16,94,63,50,29]),([w17,w51,w67,w86,w101],[1,6,3,30,12,29,43,35,7,41,59,2,8,68,18,40,54,63,33,36]),([w37,w67,w80,w86,w101],[7,59,8,6,1,3,15,2,29,68,41,54,84,71,35,18,33]),([w32,w52,w67,w70,w101],[13,31,12,30,14,29,50,36,79,1,15,63,17,18,7,32,16]),([w51,w67,w70,w86,w101],[30,117,79,1,6,3,12,2,8,68,18,7,31,35,32,71,29,43,16,33,36])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x3_ok : K true s18_T s18_t 3 s18_D3 s18_G4x3 = true := rfl
noncomputable def s18_G4x4 : List StP := [([w47,w67,w75,w101,w113],[7,37,11,1,2,6,68,67,29,48,41,54,33,43,12,17,0]),([w40,w67,w82,w86,w101],[19,59,8,6,1,2,12,18,7,60,64,52,71,43,33,69,0]),([w52,w67,w77,w101,w113],[7,9,38,1,3,6,2,33,13,29,15,10,53,65,43,12,17,0]),([w1,w67,w82,w97,w113],[19,38,1,3,6,61,13,2,14,7,65,62,63,16,12,0]),([0xababab00ababab00,w67,w82,w86,w101],[19,41,59,1,2,6,12,29,68,18,7,40,54,46,47,35,49,33,36]),([w58,w67,w96,w104],[11,1,39,166,122,304,123,12,23,24,25,305,2,121,22,4,67,29,124,16,87,7,13]),([w52,w67,w70,w97,w101],[30,13,31,88,14,8,17,63,7,34,12,32,71,29,1,16,36]),([w58,w67,w96,w106],[7,1,19,20,363,21,15,50,62,337,6,5,2,4,3,138,30,101,16,12,0]),([w52,w66,w70,w86,w101],[30,117,79,7,9,11,8,2,68,63,41,31,12,35,17,40,29,42,16,33])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x4_ok : K true s18_T s18_t 3 s18_D3 s18_G4x4 = true := rfl
noncomputable def s18_G4x5 : List StP := [([w2,w16,w52,w82,w86],[19,52,42,2,217,12,29,16,84,1,45,3,6,13,15]),([w2,w52,w82,w84,w113],[19,37,39,7,41,12,70,1,3,6,2,50,13,84,94,62,16,29,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x5_ok : K true s18_T s18_t 3 s18_D3 s18_G4x5 = true := rfl
noncomputable def s18_G4x6 : List StP := [([w2,w14,w30,w82,w86],[42,39,19,37,11,40,29,2,46,16,6,57,50,1,12,13]),([w52,w82,w86,w104,w110],[1,52,6,12,88,2,42,179,39,29,22,38,10,73,19]),([w1,w36,w82,w86,w110],[2,1,42,6,12,73,84,38,39,52,72,29,19,10]),([w2,w15,w52,w82,w86],[41,42,19,52,59,30,29,2,90,16,1,45,12,3,6,88,15,81,22]),([w52,w82,w86,w106,w110],[1,5,91,14,15,2,42,52,19,37,39,92,7,53,12,65,16]),([w2,w51,w82,w86,w113],[19,41,59,7,1,3,6,50,2,61,84,94,62,16,63,12]),([w2,w82,w86,w95,w101],[7,19,12,88,37,39,42,215,1,2,45,43,13,29,16,90,0]),([w52,w82,w86,w106,w111],[1,5,49,50,14,15,59,42,52,19,37,39,62,7,53,40,65,16])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x6_ok : K true s18_T s18_t 3 s18_D3 s18_G4x6 = true := rfl
noncomputable def s18_G4x7 : List StP := [([w30,w82,w86,w105,w110],[72,52,12,29,2,38,19,6,42,47,11,73,40]),([w30,w55,w82,w86,w110],[52,1,29,12,13,39,19,37,6,42,47,53,16,11,40]),([w29,w30,w82,w86,w101],[39,19,37,11,40,29,42,16,1,12,13,2,46,68,6,57,49,50,36]),([w52,w75,w78,w86,w110],[1,3,6,2,42,52,29,88,15,7,9,11,54,12,41,63]),([w52,w82,w86,w105,w110],[72,52,6,12,88,2,42,19,38,29,5,1,10,73,40]),([w33,w52,w82,w86,w101],[19,37,39,5,7,40,29,42,16,1,77,15,59,93,14,45,43,55,0]),([w2,w52,w82,w86,w106],[19,37,39,7,65,14,42,16,1,5,49,50,15,2,84,62,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x7_ok : K true s18_T s18_t 3 s18_D3 s18_G4x7 = true := rfl
noncomputable def s18_G4x8 : List StP := [([w36,w49,w82,w86,w110],[52,1,2,72,29,12,13,19,42,22,53,84,39,11]),([w2,w36,w82,w86,w101],[39,2,19,11,12,29,42,1,44,13,8,16,89,49,34,84]),([w6,w52,w82,w86,w110],[52,42,2,22,1,55,73,12,19,38,6,13,14,7]),([w37,w82,w86,w101,w110],[6,1,3,15,2,12,52,8,19,59,166,71,22,7,53,86,60,84]),([w2,w52,w80,w86,w113],[7,9,11,41,1,3,6,50,2,61,16,84,94,62,63,29]),([w2,w37,w82,w86,w101],[19,59,8,7,60,15,52,6,1,3,2,12,16,71,89,43,50,84]),([w52,w82,w86,w101,w107],[1,3,6,29,88,15,93,42,52,19,37,39,81,71,22,7,53,55,40,16])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x8_ok : K true s18_T s18_t 3 s18_D3 s18_G4x8 = true := rfl
noncomputable def s18_G4x9 : List StP := [([w2,w47,w82,w86,w113],[19,37,39,7,41,42,6,50,2,61,16,1,62,63,12,0]),([w2,w30,w82,w86,w113],[39,19,37,11,41,42,1,61,2,50,16,46,67,6,74,12]),([w2,w52,w82,w88,w113],[8,41,59,30,19,40,12,1,3,6,50,2,61,13,84,94,62,16,29]),([w2,w52,w82,w97,w113],[19,38,7,65,14,1,3,6,61,13,2,62,63,16,12,0]),([w2,w32,w52,w82,w113],[19,50,37,39,7,65,14,2,5,1,12,16,15,63,0]),([w2,w52,w75,w82,w113],[19,37,39,41,7,42,29,50,2,61,94,67,88,15,1,12,81,63,0]),([w2,w13,w52,w82,w113],[41,19,37,39,30,42,29,2,61,50,94,12,46,1,3,6,88,15]),([w2,w52,w82,w86,w112],[19,37,39,7,41,29,42,58,2,47,88,15,16,84,81,62,45,1,50,12]),([w2,w52,w81,w86,w113],[7,9,11,19,21,41,131,1,3,6,50,2,61,16,84,94,62,63,23])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x9_ok : K true s18_T s18_t 3 s18_D3 s18_G4x9 = true := rfl
noncomputable def s18_G4x10 : List StP := [([w31,w52,w82,w86,w110],[52,42,2,1,12,29,16,19,179,47,13,15,37,39,83,40]),([w2,w37,w82,w86,w113],[19,59,8,7,41,52,6,1,3,61,2,50,16,94,62,84,15,0]),([w2,w52,w80,w86,w101],[7,9,11,41,1,29,54,3,6,88,15,2,90,16,12,22,43,50]),([w2,w47,w75,w86,w101],[7,37,11,41,1,29,42,2,6,48,47,57,16,12,58,43,0]),([w52,w79,w82,w86,w110],[2,52,42,179,6,12,88,19,38,1,73,29,5,10,40]),([w36,w82,w86,w104,w110],[1,52,72,12,29,2,179,42,22,39,11,73,84]),([w2,w52,w77,w86,w101],[7,9,38,10,65,29,42,1,3,6,13,15,2,90,16,12,85,43,0]),([w3,w52,w82,w86,w101],[19,37,39,5,7,40,29,42,1,77,15,59,90,16,14,45,83,34]),([w0,w52,w82,w86,w106],[19,37,39,7,65,14,42,1,5,49,50,15,16,90,84,62,29]),([w2,w56,w82,w86,w101],[19,37,39,7,12,88,42,105,1,2,13,29,90,16,45,43,107])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x10_ok : K true s18_T s18_t 3 s18_D3 s18_G4x10 = true := rfl
noncomputable def s18_G4x11 : List StP := [([w47,w75,w86,w101,w110],[1,2,6,29,48,47,42,52,7,37,11,12,54,41,16]),([w30,w49,w82,w86,w110],[52,1,29,12,13,39,19,37,6,42,47,53,84,11,40]),([w32,w49,w82,w86,w110],[6,1,3,12,19,59,52,47,53,86,84,15,22,7,60,0]),([w1,w30,w82,w86,w110],[2,47,42,6,12,73,19,38,1,52,29,5,10,40]),([w1,w82,w86,w97,w110],[1,42,6,13,2,19,38,14,87,52,7,12,65,0]),([w52,w77,w86,w101,w110],[1,3,6,13,29,15,2,42,7,9,38,12,22,10,53,73,65,16,0]),([w58,w67,w86,w93,w110],[1,31,15,22,18,127,126,45,43,72,87,129,79,7,2,12,61,16,84,0]),([w2,w58,w67,w95,w113],[1,144,33,7,50,2,17,12,88,135,121,23,25,13,29,0]),([w2,w26,w37,w67,w86],[18,1,126,2,63,7,158,33,3,6,32,62,15,120,119,25,145,143,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x11_ok : K true s18_T s18_t 3 s18_D3 s18_G4x11 = true := rfl
noncomputable def s18_G4x12 : List StP := [([w52,w80,w86,w101,w110],[1,3,6,29,88,15,2,93,8,7,9,11,12,54,42,41,53,34,16]),([w2,w17,w52,w86,w113],[30,7,9,11,41,42,1,6,3,62,94,16,50,2,61,63,12,0]),([w29,w52,w82,w86,w113],[19,37,39,7,41,42,1,3,6,50,2,61,16,84,94,62,63,12]),([w33,w52,w58,w67,w113],[50,2,33,5,1,145,30,7,17,12,29,13,15,23,25,141,0]),([w2,w23,w37,w58,w86],[129,7,2,8,19,21,69,95,119,32,120,1,143,15,6,3,61,12,94,62,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x12_ok : K true s18_T s18_t 3 s18_D3 s18_G4x12 = true := rfl
noncomputable def s18_G4x13 : List StP := [([w37,w59,w67,w86,w101],[6,1,3,19,59,8,15,2,12,126,7,71,18,43,60,52,32,144,158]),([w52,0xcc88fca8cc88fca8,w67,w86,w101],[1,3,6,7,9,38,13,29,15,2,28,18,10,12,17,43,65,42,32,144,36])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x13_ok : K true s18_T s18_t 3 s18_D3 s18_G4x13 = true := rfl
noncomputable def s18_G4x14 : List StP := [([w58,w65,w67,w97,w113],[1,121,2,10,38,111,101,62,88,48,63,7,50,13,11,139,16,12]),([w15,w50,w82,w86,w101],[19,8,39,1,7,40,42,54,59,47,29,64,52,81,22,43]),([w52,w54,w82,w86,w101],[19,37,39,1,3,6,29,88,15,42,52,7,40,16,81,22,43,53,73,0]),([w49,w54,w58,w67,w86],[84,18,127,126,129,79,33,69,1,114,2,30,7,12,29,16,81,22,31,0]),([w23,w29,w52,w58,w86],[131,120,113,16,1,63,12,29,7,9,11,19,21,103,3,6,13,61,23,25])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G4x14_ok : K true s18_T s18_t 3 s18_D3 s18_G4x14 = true := rfl
noncomputable def s18_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s18_G4x0) (BL s18_G4x1)) (BL s18_G4x2)) (BN (BL s18_G4x3) (BL s18_G4x4))) (BL [])) (BL s18_G4x5)) (BN (BN (BN (BN (BN (BL s18_G4x6) (BL s18_G4x7)) (BN (BL s18_G4x8) (BL s18_G4x9))) (BN (BL s18_G4x10) (BN (BL s18_G4x11) (BL s18_G4x12)))) (BL s18_G4x13)) (BL s18_G4x14)))
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I3 s18_G4x0_ok) (LL s18_B s18_W s18_I3 s18_G4x1_ok)) (LL s18_B s18_W s18_I3 s18_G4x2_ok)) (LN (LL s18_B s18_W s18_I3 s18_G4x3_ok) (LL s18_B s18_W s18_I3 s18_G4x4_ok))) levelEmpty) (LL s18_B s18_W s18_I3 s18_G4x5_ok)) (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I3 s18_G4x6_ok) (LL s18_B s18_W s18_I3 s18_G4x7_ok)) (LN (LL s18_B s18_W s18_I3 s18_G4x8_ok) (LL s18_B s18_W s18_I3 s18_G4x9_ok))) (LN (LL s18_B s18_W s18_I3 s18_G4x10_ok) (LN (LL s18_B s18_W s18_I3 s18_G4x11_ok) (LL s18_B s18_W s18_I3 s18_G4x12_ok)))) (LL s18_B s18_W s18_I3 s18_G4x13_ok)) (LL s18_B s18_W s18_I3 s18_G4x14_ok)))
noncomputable def s18_G5x0 : List StP := [([w30,w47,w67,w86,w101],[2,165,167,38,1,19,7,29,172,12,173,17,45,44,46,6,11,47,48,168,16,49,40,41,42,170,33,34,35,36]),([w47,w67,w82,w92,w101],[19,174,38,13,166,48,175,168,8,169,176,16,17,170,7,29,40,12,42,1,44,43,34,36,0]),([w39,w47,w67,w82,w101],[13,174,169,19,29,40,12,166,173,1,177,17,50,34,36,170,8,37,51,38,39,47,168,16,18,7,176,42,44,43]),([w47,w67,w75,w86,w101],[7,47,37,2,38,11,1,6,172,29,48,173,16,17,18,41,165,171,42,12,188,164,35,44,0]),([w47,w67,w82,w86,w92,w101],[19,38,6,13,2,169,8,17,16,7,65,70,42,1,175,188,43,12,33,66,0]),([w11,w30,w67,w82,w86,w101],[2,51,19,195,12,35,17,59,41,8,1,29,18,75,70,16,48,47,6,49]),([w30,w43,w67,w82,w86,w101],[2,8,19,37,1,29,12,17,46,38,167,189,16,196,40,6,49,33,36,0]),([w52,w67,w82,w91,w101],[19,8,37,13,65,77,1,174,5,6,12,14,15,16,17,7,29,40,38,170,22,43,34,36,0]),([w41,w52,w67,w82,w101],[12,8,13,14,220,15,168,19,29,40,22,1,17,50,34,36,37,51,38,39,176,3,5,6,189,16,18,7,42,170,43]),([w52,w67,w82,w86,w91,w101],[19,37,59,1,3,6,13,2,8,17,16,7,65,41,38,22,43,12,33,66]),([w43,w67,w82,w86,w97,w101],[38,221,13,88,220,51,2,17,16,7,19,37,8,48,22,1,47,43,12,33,66,0]),([w43,w52,w82,w86,w100,w101],[59,97,40,65,220,38,41,17,16,1,3,6,60,19,37,8,22,7,43,29,33,55,0]),([w52,w67,w82,w92,w101],[19,174,38,13,166,1,98,48,175,12,168,14,15,169,16,17,170,7,29,40,42,44,43,34,36,0]),([w39,w52,w67,w82,w101],[12,8,13,14,220,15,168,19,29,40,22,1,17,50,34,36,37,51,38,39,176,3,47,177,16,18,189,7,42,170,43]),([w52,w67,w82,w86,w92,w101],[19,38,1,3,6,13,2,169,222,8,17,16,7,65,70,42,98,175,223,22,43,12,33,66]),([w47,w67,w82,w86,w97,w101],[19,38,6,13,88,220,8,2,17,16,7,65,42,1,99,164,43,12,33,66,0]),([w30,w49,w67,w82,w86,w101],[8,39,19,37,1,29,12,13,2,46,68,171,6,22,47,189,17,11,40,16,57,50,36,0]),([w1,w30,w67,w82,w86,w101],[2,19,38,47,5,6,12,88,15,17,1,29,18,16,46,10,40,49,50,36,0]),([w52,w67,w77,w86,w101],[7,9,2,38,172,1,3,5,6,13,173,29,14,15,16,17,163,10,65,41,189,42,22,12,175,43,33,35,66,0]),([w1,w67,w82,w86,w97,w101],[19,38,1,3,6,13,2,14,17,7,65,16,22,47,45,43,12,8,18,0]),([w52,w67,w82,w97,w100,w101],[65,77,1,13,6,8,88,14,17,16,30,40,12,19,22,43,174,29,36,0]),([w52,w67,w77,w82,w86,w101],[19,38,165,2,8,172,13,29,15,17,16,7,65,42,1,174,12,81,175,33,66,0]),([w52,w71,w82,w86,w101],[19,8,37,59,38,39,1,169,5,172,40,77,14,15,16,17,18,163,7,41,29,42,171,22,43,33,100,35,55,0]),([w46,w52,w82,w86,w101],[19,8,37,38,51,39,7,230,231,29,40,41,211,220,16,42,17,1,166,3,5,6,172,88,14,15,18,22,81,34,71,43,33,35,66,0]),([w32,w49,w67,w82,w86,w101],[19,59,166,6,1,3,12,2,68,102,8,22,47,15,18,7,60,16,45,43,61,0]),([w32,w52,w67,w82,w100,w101],[13,40,12,211,5,1,29,101,36,60,51,65,8,14,15,16,17,18,30,19,22,43]),([w52,w67,w82,w86,w101,w102],[8,41,59,1,3,6,29,88,15,2,17,18,30,70,42,211,198,19,81,71,22,34,36,12,35]),([w56,w67,w82,w86,w101],[19,8,37,2,38,39,165,172,1,167,12,13,88,29,16,17,18,7,250,59,42,171,22,43,33,76,35,36,0]),([w45,w67,w82,w86,w101],[19,8,37,2,38,39,1,165,22,47,167,12,13,168,16,17,18,7,251,29,40,220,42,170,43,33,34,35,36]),([w52,w67,w82,w86,w99,w101],[19,37,39,1,3,6,8,2,68,16,7,41,42,22,35,43,12,33,17]),([w52,w67,w82,w86,w89,w101],[19,41,39,1,3,6,88,2,14,51,8,17,18,7,38,16,22,209,256,43,12,35]),([w52,w67,w82,w86,w88,w101],[8,41,59,1,3,6,12,13,2,68,16,30,40,260,19,54,22,35,43,29,36,17]),([w37,w67,w82,w86,w101,w113],[19,59,8,6,1,3,2,68,242,7,41,54,22,71,35,43,33,34,15,18,0]),([w52,w62,w82,w86,w101],[19,8,37,2,38,39,1,170,3,5,6,12,13,14,15,16,68,35,7,272,217,29,40,41,42,198,199,22,43,34,36,0]),([0x5a5a5a5a5a5a5a5a,w58,w67,w86,w101],[1,2,3,4,5,6,11,8,9,7,29,12,13,18,17,82,37,211,115,284,116,22,23,24,25,26,27,28,117,16,79,120,33,34,35,36]),([w58,w67,w86,w93,w101],[7,1,19,20,284,21,15,22,311,6,5,2,4,3,16,45,46,43,138,30,331,8,31,32,333,278,12,61,273,18,0]),([w43,w58,w67,w97,w100,w101],[13,140,125,139,51,342,17,16,1,30,12,23,25,88,48,22,26,28,141,7,32,8,29,36,0]),([0x0f0a0f000f0a0f00,w52,w58,w67,w96,w101],[2,314,278,229,1,30,29,33,274,277,3,6,7,9,11,12,13,51,16,19,21,23,25,133,43,103,36,0]),([0x0ff00ff00ff00ff0,w52,w58,w67,w101],[12,2,88,14,51,13,22,25,24,1,23,29,103,141,7,35,36,34,17,33,3,4,5,6,8,138,136,139,16,18,40,211,249,26,27,28,143,145]),([0x0f0ff0f00f0ff0f0,w52,w58,w67,w86],[18,16,51,17,2,1,28,27,22,26,32,131,7,36,29,12,35,3,4,5,6,129,8,13,14,15,42,211,208,23,24,25,130]),([w23,w37,w58,w67,w86,w101],[2,8,234,1,30,76,34,15,18,442,84,6,3,7,12,19,21,22,71,127,126,95,33,69,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_ok : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
noncomputable def s18_G5x1 : List StP := [([0x000000fc000000fc,w52,w67,w82,w86,w101],[2,172,168,41,19,261,12,17,37,39,1,3,6,29,88,15,68,16,30,54,71,35,43,33]),([w52,w67,w82,w86,0xfffcff00fffcff00,w101],[19,37,39,1,3,6,8,2,168,172,68,16,7,41,54,108,34,261,22,35,43,12,33,17]),([w52,w67,w82,w86,0xff00fffcff00fffc,w101],[19,37,39,1,3,6,12,13,8,2,68,16,30,40,70,260,247,54,81,22,35,43,29,36,17]),([w52,w67,w80,w86,w101],[7,8,9,2,10,11,1,3,5,6,29,88,14,15,16,68,35,41,163,76,54,22,34,12,17,33,0]),([w52,w67,w80,w82,w86,w101],[19,37,39,168,2,172,29,88,15,68,16,41,7,54,1,34,12,35,17,81,33,0]),([w52,w67,0xfc00fcfcfc00fcfc,w82,w86,w101],[19,37,39,8,2,170,47,12,13,15,68,16,260,163,31,40,29,54,1,17,35,36]),([0x3322330033223300,w52,w67,w96,w101],[1,4,6,5,2,3,7,30,12,229,134,43,22,33,133,326,9,10,11,305,25,140,353,47,294,16,383,71,40,31,32,137,0]),([w26,w37,w67,w86,w101],[3,5,4,1,2,6,7,30,71,22,34,76,15,126,43,35,18,8,353,25,429,60,331,52,31,32,381,33,158,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x1_ok : K true s18_T s18_t 4 s18_D4 s18_G5x1 = true := rfl
noncomputable def s18_G5x2 : List StP := [([w34,w52,w67,w82,w101],[12,8,13,14,2,15,19,29,40,41,22,1,17,33,34,220,36,37,38,39,168,3,5,6,189,16,18,7,240,42,197,43]),([w9,w67,w82,w86,w101],[19,8,37,2,38,39,1,168,3,5,6,189,12,13,14,15,16,17,18,7,268,29,40,41,42,197,22,43,33,34,220,36]),([w51,w67,w82,w86,w101],[19,8,41,2,59,1,168,3,5,6,12,15,16,68,35,18,7,242,29,40,54,170,22,43,33,34,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x2_ok : K true s18_T s18_t 4 s18_D4 s18_G5x2 = true := rfl
noncomputable def s18_G5x3 : List StP := [([w2,w52,w82,w86,w110],[52,179,8,42,2,72,206,208,55,29,12,54,19,198,199,1,166,3,5,6,171,13,14,15,16,82,84,22,45,46,43,0]),([w52,w67,w82,w96,w101],[19,168,37,2,38,39,166,1,3,5,6,12,13,14,15,16,33,197,7,229,29,40,41,53,22,43,34,36,0]),([w31,w52,w67,w82,w86,w101],[8,2,167,241,19,163,1,29,12,17,16,46,37,39,168,47,13,15,68,31,40,22,83,50,36,0]),([w52,w67,w82,w86,w96,w101],[19,37,39,1,3,6,168,2,242,8,68,16,7,41,54,22,164,35,43,12,33,17,0]),([w52,w67,w82,w86,w87,w101],[19,38,1,3,6,13,2,14,8,68,18,7,65,54,16,22,35,43,12,66,17]),([w52,w67,w79,w82,w86,w101],[19,38,2,8,167,168,5,6,12,88,15,16,90,18,10,40,29,1,46,17,85,50,36,0]),([w52,w67,w78,w82,w86,w113],[19,37,39,2,68,8,1,3,6,16,84,54,210,7,41,43,33,35,34,17,62,164,12,0]),([w4,w52,w67,w82,w86,w113],[8,2,68,210,19,54,1,34,35,33,17,252,37,39,43,109,49,16,84,32,41,94,71,63,12]),([w4,w14,w52,w67,w82,w86],[17,8,2,68,263,19,54,1,36,12,29,90,16,171,43,22,34,37,39,109,49,13,15,32,40]),([w17,w52,w67,w86,w101,w113],[1,6,3,30,71,22,43,35,261,7,9,11,8,2,68,41,54,33,34,12,17,0]),([w28,w58,w67,w96,w101],[1,2,121,4,314,315,7,316,29,12,13,305,33,298,11,39,166,122,123,23,24,25,133,22,134,67,124,16,31,135,8,36,0]),([w32,w58,w67,w96,w101],[6,2,5,1,4,3,7,314,30,166,12,278,375,33,333,19,20,376,21,15,8,47,294,133,22,134,43,138,51,16,31,32,18,0]),([w52,w58,w67,w86,0xfff05550fff05550,w101],[1,5,30,10,11,12,14,15,2,51,8,16,90,18,38,111,23,25,45,43,7,131,32,29,101,36,273,17]),([w52,w67,w70,w86,w101,w113],[30,117,79,1,6,3,8,2,68,7,31,143,35,32,171,71,22,43,271,163,33,34,12,17,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x3_ok : K true s18_T s18_t 4 s18_D4 s18_G5x3 = true := rfl
noncomputable def s18_G5x4 : List StP := [([w14,w30,w67,w82,w86,w101],[2,8,19,171,6,47,34,17,39,37,1,29,12,13,68,11,40,54,35,49,36,0]),([w52,w67,w82,w86,w106],[19,8,37,51,38,39,1,169,5,49,172,50,14,15,220,2,16,17,18,7,232,65,41,101,42,22,62,33,35,12,0]),([w52,w67,w82,w86,w101,w106],[19,37,39,1,5,8,14,15,172,2,234,7,65,171,211,71,22,43,50,34,12,17,0]),([w44,w52,w82,w86,w101],[19,8,37,38,2,39,7,244,231,29,40,41,12,16,42,198,17,199,1,170,3,5,6,172,13,14,15,18,22,43,33,34,35]),([w7,w52,w67,w82,w86,w101],[8,2,199,41,19,22,1,34,12,29,17,59,3,6,13,90,16,30,40,171,45]),([w36,w67,w82,w86,w101],[39,8,2,172,19,1,167,44,165,29,12,13,18,17,11,203,59,84,42,22,49,33,34,35,36,0]),([w15,w52,w67,w82,w86,w101],[2,8,41,257,19,1,22,12,35,17,59,3,6,29,88,15,18,30,70,42,81,43,0]),([w52,w67,w82,w86,w104],[52,8,172,18,38,39,1,166,5,6,258,12,88,14,189,2,16,17,10,55,29,41,42,19,179,22,43,35,66,0]),([w52,w67,w82,w86,w101,w104],[8,38,39,1,3,6,12,88,15,166,18,2,203,10,29,211,198,19,22,34,36,17,0]),([w52,w67,w82,w86,w90,w101],[19,37,39,1,3,6,8,2,51,17,18,7,41,80,22,71,209,254,43,12,35]),([w37,w67,w82,w86,w101],[19,8,59,2,172,6,5,1,3,15,34,12,18,7,234,60,41,76,84,52,22,71,43,33,35,69,0]),([w52,w69,w82,w86,w101],[19,170,37,2,38,39,171,1,3,5,6,12,8,13,14,15,197,42,52,163,22,7,29,40,41,198,16,199,43,53,107,35,36]),([w49,w58,w67,w86,w104],[18,1,127,128,22,126,11,8,31,79,12,274,301,17,273,302,39,166,122,303,123,23,24,25,2,121,4,43,29,124,16,7,13,0]),([w23,w52,w58,w67,w97,w101],[13,88,278,14,1,175,136,12,29,17,354,140,125,7,10,8,19,21,23,25,26,28,146,36,0]),([w49,w58,w67,w86,w106],[1,51,22,8,49,7,31,120,15,311,334,18,273,361,19,20,362,21,50,62,6,5,2,4,3,138,30,101,16,12,0]),([w7,w32,w52,w58,w67,w101],[14,12,29,8,15,1,22,136,7,17,13,23,25,141,30,34,16,5,138,90,84,65,45,31]),([w23,w32,w52,w58,w67,w101],[12,34,29,51,14,15,1,177,136,17,382,13,23,25,7,50,36,5,9,11,61,18,19,21,26,28,146]),([w23,w49,w52,w58,w67,w86],[17,274,16,2,90,1,63,30,12,50,29,18,26,28,7,33,3,6,9,11,13,61,19,21,23,25,103,0]),([w2,w52,w58,w67,w84,w113],[8,2,33,1,144,7,35,17,12,3,6,32,119,120,50,13,84,94,62,23,25,145,143,16,29,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x4_ok : K true s18_T s18_t 4 s18_D4 s18_G5x4 = true := rfl
noncomputable def s18_G5x5 : List StP := [([w30,w55,w67,w82,w86,w101],[8,39,19,37,1,29,12,13,2,46,68,193,6,47,189,17,11,40,50,36,0]),([w30,w67,w82,w86,w101,w105],[38,19,44,29,12,18,8,46,2,11,40,6,47,50,36,17,0]),([w52,w67,w82,w86,w101,w105],[19,38,44,5,6,12,88,15,46,8,18,2,203,10,40,29,45,22,1,50,36,17,0]),([w51,w67,w82,w86,w101,w113],[19,41,59,1,3,6,8,2,68,234,7,54,22,71,35,43,33,34,12,16,0]),([w26,w51,w67,w86,w101],[1,4,6,5,2,3,7,30,25,22,76,12,150,43,35,149,8,117,112,124,328,63,68,126,34,40,31,32,33,137,0]),([w26,w52,w66,w67,w86,w101],[1,6,3,271,254,7,71,29,43,149,8,2,9,11,68,63,30,34,76,25,35,28,40,42,33,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x5_ok : K true s18_T s18_t 4 s18_D4 s18_G5x5 = true := rfl
noncomputable def s18_G5x6 : List StP := [([w47,w67,w82,w86,w101,w113],[19,37,39,6,8,2,68,168,7,41,54,1,71,35,43,164,33,34,12,17,0]),([w30,w67,w82,w86,w101,w113],[39,19,37,1,8,2,68,172,11,41,54,47,6,35,49,164,33,34,12,17,0]),([w52,w67,w82,w97,w101,w113],[19,38,1,3,6,8,2,33,13,14,7,53,65,71,43,175,50,34,229,12,17,0]),([w6,w52,w67,w82,w86,w101],[8,2,19,38,22,1,34,14,12,17,3,6,13,18,7,65,16,71,45,36,0]),([w52,w53,w67,w82,w86],[2,16,17,8,18,19,37,38,39,1,170,3,5,6,172,12,13,14,15,42,197,22,83,33,35,220,7,233,29,40,41]),([w32,w52,w67,w82,w101,w113],[2,19,100,34,5,1,33,50,197,12,37,39,61,8,168,14,15,7,53,65,43,177,17,0]),([w49,w52,w67,w82,w86,w113],[8,19,54,1,35,83,33,220,17,37,39,3,6,50,2,61,16,172,7,41,22,62,63,12,0]),([w1,w52,w67,w82,w86,w113],[2,19,38,1,5,50,35,33,17,232,49,8,16,18,7,41,22,62,63,12,0]),([w52,w72,w82,w86,w101],[19,170,37,2,38,39,172,1,3,5,6,12,104,13,14,15,17,18,163,44,7,29,40,41,82,42,198,16,199,22,83,33,34,35,55]),([w52,w57,w67,w82,w86],[2,16,17,8,18,19,37,38,39,1,170,3,5,6,259,12,13,14,15,42,197,22,43,33,35,34,7,29,40,41]),([w52,w67,w82,w86,w101,w112],[19,37,39,44,2,47,29,88,15,68,8,168,172,7,41,54,81,71,58,35,22,261,1,33,34,12,17,0]),([w52,w67,w75,w82,w101,w113],[19,37,39,8,2,47,68,29,88,15,41,7,54,1,33,34,35,12,94,81,164,17,0]),([w13,w52,w67,w82,w101,w113],[2,8,41,19,22,35,34,33,12,29,262,37,39,1,3,6,68,88,15,30,54,43,164,17,0]),([w67,w82,w86,w94,w101],[7,267,19,29,40,41,12,8,37,38,2,39,16,42,197,17,22,1,170,3,5,6,172,109,13,14,15,33,68,220,18]),([w1,w58,w67,w97,w113],[1,2,3,4,5,6,7,334,10,61,314,13,16,14,19,20,335,21,101,336,50,62,46,63,337,136,30,12,0]),([w1,w23,w52,w58,w67,w86],[17,82,16,2,28,26,7,10,12,66,18,8,1,63,30,50,29,127,126,19,21,23,25,103,0]),([w23,w51,w58,w67,w86,w101],[2,8,242,1,30,12,34,29,35,311,16,3,6,7,68,18,19,21,23,25,149,43,146,33,36,0]),([w37,w58,w66,w67,w86,w101],[6,1,3,8,2,7,15,29,68,234,19,21,71,149,43,30,76,84,35,18,138,129,33,0]),([w52,w67,w81,w86,w101,w113],[7,9,11,1,3,6,8,2,68,166,19,21,41,54,22,71,35,43,261,254,33,34,23,26,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x6_ok : K true s18_T s18_t 4 s18_D4 s18_G5x6 = true := rfl
noncomputable def s18_G5x7 : List StP := [([w50,w82,w86,w101,w110],[1,180,2,22,47,178,12,8,13,170,179,42,52,39,203,29,171,204,19,7,53,34,54,55,40,16,166,0]),([0xa8a8fcfca8a8fcfc,w52,w67,w82,w86,w101],[165,2,8,245,19,163,1,29,12,16,17,37,39,44,172,13,15,18,105,40,42,43,33]),([w52,w67,w75,w78,w86,w101],[7,9,11,1,3,6,2,22,47,29,88,15,90,16,41,209,261,12,58,108,17,0]),([w52,w67,w80,w86,w101,w113],[7,9,11,1,3,6,8,2,68,41,54,22,71,35,43,254,33,34,29,16,0]),([w26,w52,w67,w97,w101],[13,1,140,14,2,7,30,175,25,353,76,12,28,43,22,33,17,328,10,8,349,63,34,40,42,31,32,137,0]),([w26,w32,w52,w67,w101],[25,14,1,76,12,8,51,15,7,30,177,28,43,22,33,17,140,351,353,34,40,50,137,9,10,11,63,381,126,42,31,32,0]),([w52,w67,w70,w86,w101],[30,8,117,2,31,79,1,6,5,3,12,13,63,17,18,7,164,254,34,32,71,22,29,16,33,35,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x7_ok : K true s18_T s18_t 4 s18_D4 s18_G5x7 = true := rfl
noncomputable def s18_G5x8 : List StP := [([w25,w52,w67,w86,w101,w103],[1,6,3,7,31,12,22,43,163,9,11,13,8,2,103,32,41,50,34,28]),([w2,w14,w52,w59,w67,w86],[28,8,2,157,35,19,137,12,29,90,16,1,45,32,31,50,3,6,119,120,13,15,214])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x8_ok : K true s18_T s18_t 4 s18_D4 s18_G5x8 = true := rfl
noncomputable def s18_G5x9 : List StP := [([w52,w82,w85,w86,w101,w110],[1,3,6,8,2,29,88,15,42,52,19,37,39,44,81,22,7,12,54,41,40,16]),([w2,w52,w82,w84,w86,w101],[19,37,39,7,41,12,70,42,1,3,6,2,170,13,8,90,16,22,45,43,29,214,0]),([w50,w58,w67,w85,w86,w101],[1,114,2,7,11,8,29,17,18,19,21,44,81,22,26,28,105,30,141,16,12,35]),([w2,w52,w59,w67,w86,w113],[8,2,157,35,19,50,151,144,28,169,1,3,6,32,119,120,61,16,84,218,94,62,63,145,143,146,12]),([w2,w52,w82,w86,w101,w110],[8,2,206,29,12,1,3,6,13,15,170,22,34,0]),([w38,w52,w58,w67,w86,w110],[18,17,2,28,26,31,131,12,29,16,1,3,6,72,132,13,15,301,84,23,25,85,83,130,113,0]),([w52,w58,w64,w67,w86,w103],[1,3,6,2,51,7,9,11,12,13,61,90,16,169,252,19,21,23,25,63,32,76,17,103,131,50,29]),([w2,w16,w52,w58,w67,w86],[35,18,17,2,28,26,131,12,29,16,84,1,45,32,31,3,6,119,120,13,15,23,25,0]),([0xaaaaa000aaaaa000,w58,w67,w86,w101,w109],[1,114,2,7,79,29,8,68,273,19,21,81,71,149,35,22,141,31,30,33,34,12,16]),([w2,w52,w58,w67,w86,w103],[8,2,1,169,252,7,50,12,17,3,6,32,119,120,13,61,90,16,23,25,63,145,146,29,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x9_ok : K true s18_T s18_t 4 s18_D4 s18_G5x9 = true := rfl
noncomputable def s18_G5x10 : List StP := [([w25,w52,w67,w86,w103],[1,2,6,5,51,3,7,32,171,169,12,22,76,94,17,252,8,9,10,11,13,429,61,430,63,28,126,50,42,144,151,137])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x10_ok : K true s18_T s18_t 4 s18_D4 s18_G5x10 = true := rfl
noncomputable def s18_G5x11 : List StP := [([w36,w52,w82,w86,w101,w110],[2,1,44,29,12,42,202,19,3,6,88,15,170,38,39,22,10,53,55,82,0]),([w2,w14,w52,w82,w86],[42,197,19,8,37,38,2,39,7,216,217,29,40,41,12,16,90,82,1,45,46,22,50,218,170,3,5,6,13,14,15,0]),([w52,w67,w82,w86,w103],[19,8,37,2,38,39,1,169,3,5,6,189,12,13,61,220,16,17,18,7,252,50,70,42,171,94,22,33,35,36,0]),([w52,w67,w82,w86,w101,w103],[19,37,39,1,3,6,12,13,8,2,7,70,171,41,199,22,43,212,254,50,34,29,17,0]),([w52,w58,w67,w86,w104,w110],[18,127,126,129,79,12,88,2,17,301,273,1,31,23,25,26,28,22,130,29,131,10,66,16,0]),([w6,w52,w58,w67,w86,w110],[18,17,2,28,26,31,131,36,66,12,16,273,127,126,129,79,13,84,1,147,137,45,130,14,7,0]),([w52,w58,w67,w86,w106,w111],[1,5,49,30,31,120,50,14,15,2,17,18,334,8,273,62,26,28,92,131,7,33,12,16,0]),([w52,w58,w67,w86,w106,w110],[1,5,8,31,79,14,15,2,17,18,334,273,71,26,28,22,43,101,92,131,7,33,12,50,34,16,0]),([w36,w49,w58,w67,w86,w110],[18,1,121,2,132,72,29,12,13,16,17,26,28,131,31,33,84,23,25,22,130,11,0]),([w37,w58,w67,w86,w101,w110],[6,1,3,79,2,8,15,12,18,273,166,31,71,127,126,22,76,143,129,7,33,69,34,84,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x11_ok : K true s18_T s18_t 4 s18_D4 s18_G5x11 = true := rfl
noncomputable def s18_G5x12 : List StP := [([w4,w52,w82,w86,w110],[52,179,8,42,2,1,206,197,55,29,12,54,16,205,19,198,44,181,22,47,13,14,15,171,37,38,39,207,43,40,41]),([w29,w52,w82,w86,w101],[19,8,37,38,2,39,7,238,239,29,40,41,12,16,42,198,211,199,197,1,168,3,5,6,13,14,15,68,82,22,45,46,43,50,34,36,0]),([w50,w67,w82,w86,w101],[19,8,2,168,39,1,165,22,47,167,12,13,16,17,18,7,204,29,40,171,166,42,170,43,33,34,35,36]),([w58,w65,w67,w86,w97,w101],[1,121,2,10,38,111,88,48,22,51,47,45,43,7,13,8,338,17,139,11,131,16,12,90,18,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x12_ok : K true s18_T s18_t 4 s18_D4 s18_G5x12 = true := rfl
noncomputable def s18_G5x13 : List StP := [([w36,w82,w86,w101,w110],[1,178,2,44,180,29,8,12,13,52,42,19,204,170,22,171,203,39,11,53,34,54,55,59,84,0]),([w5,w52,w82,w86,w101,w110],[8,2,22,1,12,54,19,41,3,6,42,52,37,39,71,7,34,55,16]),([w15,w52,w82,w86,w101,w110],[2,8,1,22,12,54,42,19,3,6,29,88,15,52,41,59,81,30,70,0]),([w52,w58,w67,w86,w101,0xffff0f0affff0f0a],[1,3,6,7,2,11,12,13,14,90,8,19,21,23,25,85,43,163,164,31,32,10,50,82,29,17]),([w52,w58,w67,w86,w101,w107],[1,3,6,30,117,79,29,88,15,68,17,18,204,8,2,81,71,26,28,22,143,131,31,7,33,36,12,34,16,0]),([w1,w36,w58,w67,w86,w110],[2,17,28,26,31,131,12,66,84,273,18,126,127,79,129,29,16,1,23,25,89,49,130,10,0]),([w52,w78,w82,w86,w110],[2,179,42,8,52,1,181,3,5,6,12,13,14,15,19,170,37,38,39,171,22,205,197,53,54,34,55,46,187,29,16,72,7,40,41,0]),([w4,w52,w82,w86,w101,w110],[8,2,1,29,12,42,199,19,163,44,47,13,15,37,39,197,22,181,34,40,16]),([w2,w52,w82,w86,w113],[19,8,37,38,2,39,7,213,208,50,41,16,42,171,1,3,5,6,61,82,84,94,22,62,46,63,12,197,214,0]),([w52,w64,w67,w82,w86,w113],[2,68,51,19,37,39,1,3,6,50,61,16,84,210,33,35,76,17,7,41,42,94,62,63,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x13_ok : K true s18_T s18_t 4 s18_D4 s18_G5x13 = true := rfl
noncomputable def s18_G5x14 : List StP := [([w52,w67,w68,w82,w86],[19,8,37,2,38,39,16,17,18,1,170,3,5,6,189,12,13,14,15,42,197,7,253,29,40,41,22,33,35,76,36]),([w2,w47,w82,w86,w101],[19,8,37,38,2,39,7,183,184,29,40,41,12,42,185,166,6,186,170,13,16,56,1,187,45,44,46,43,50,34,0]),([w2,w30,w82,w86,w101],[39,38,8,19,2,37,11,191,192,29,40,41,12,42,193,171,1,194,170,13,16,46,47,6,57,49,50,34,0]),([w30,w64,w67,w82,w86,w101],[2,51,39,19,37,1,29,12,13,46,16,190,76,17,11,40,42,6,57,49,50]),([w12,w52,w82,w86,w101],[19,8,37,38,2,39,7,269,270,29,40,41,12,16,42,198,17,199,1,170,3,5,6,189,13,14,15,18,22,43,33,34,220]),([w52,w54,w58,w67,w86,w101],[204,8,2,1,3,6,30,117,79,29,88,15,17,18,22,31,7,12,278,233,16,81,26,28,131,32,33,66,0]),([w15,w50,w58,w67,w86,w101],[2,8,1,22,30,31,7,12,35,17,114,124,29,18,81,26,28,131,32,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x14_ok : K true s18_T s18_t 4 s18_D4 s18_G5x14 = true := rfl
noncomputable def s18_G5x15 : List StP := [([w47,w82,w86,w101,w110],[6,178,170,12,8,13,2,179,42,52,19,180,37,38,39,171,29,1,181,44,165,7,53,34,54,55,40,41,16,166,182,0]),([w30,w82,w86,w101,w110],[1,180,170,29,8,12,2,13,52,42,39,178,38,19,37,47,6,181,167,11,53,34,54,55,40,41,16,171,190,0]),([w49,w52,w82,w86,w110],[52,200,179,1,201,42,22,12,53,54,82,3,2,5,6,13,14,15,19,37,38,39,29,16,7,40,41,0]),([w1,w52,w82,w86,w110],[2,202,179,1,201,42,5,12,73,54,14,19,38,52,29,22,16,7,40,41,0]),([w52,w75,w82,w86,w101,w110],[8,2,47,29,88,15,42,52,19,37,39,1,12,54,41,81,22,209,7,16,0]),([w13,w52,w82,w86,w101,w110],[2,8,22,12,54,42,41,19,1,3,6,29,88,15,52,37,39,71,44,30,16]),([w52,w82,w86,w97,w101,w110],[1,3,6,13,2,14,8,42,19,38,22,181,7,12,53,73,65,197,16,0]),([w32,w52,w82,w86,w101,w110],[2,5,1,12,42,197,19,171,8,14,15,52,37,39,22,7,53,73,65,16,0]),([w30,w52,w82,w86,w101,w110],[2,1,29,12,42,197,38,19,170,5,6,88,15,22,10,53,55,40,16,0]),([w52,w67,w82,w86,w101,w109],[19,37,39,1,3,6,29,88,15,2,68,8,168,172,7,40,54,211,198,41,81,71,35,22,33,34,12,17]),([w52,w61,w82,w86,w101,w110],[8,2,1,3,6,29,88,15,42,52,19,37,39,105,12,54,35,41,81,71,22,7,55,40,16]),([w11,w52,w82,w86,w101,w110],[2,102,104,31,12,42,54,17,19,1,3,6,29,88,15,18,166,41,59,81,71,22,30,53,70,16]),([w28,w52,w82,w86,w101,w110],[2,105,29,12,42,197,19,1,3,6,88,15,93,8,168,38,39,22,10,53,36,16,0]),([w1,w58,w67,w86,w97,w110],[17,28,26,31,131,13,2,16,338,1,14,22,18,127,126,45,43,72,87,129,79,7,12,337,84,0]),([w52,w58,w67,w86,w101,0xfffff0a0fffff0a0],[1,3,6,7,9,79,13,29,15,2,17,8,204,273,19,21,81,71,26,28,22,141,31,10,33,66,34,12,16]),([w52,w58,w63,w86,w101,w110],[1,3,6,8,2,79,13,29,15,17,129,7,9,273,181,31,81,71,26,28,19,21,105,12,131,10,33,66,141,16]),([w32,w49,w58,w67,w86,w110],[6,1,3,132,2,72,12,16,18,127,126,129,79,33,69,84,31,15,22,45,43,7,61,0]),([w36,w58,w67,w86,w104,w110],[18,126,127,79,129,12,29,2,301,1,31,23,25,17,26,28,22,130,131,11,66,84,0]),([w52,w58,w66,w86,w101,w110],[1,3,6,8,2,79,29,88,15,131,129,7,9,11,181,31,81,71,42,19,21,76,12,35,17,30,33,130,141,16])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x15_ok : K true s18_T s18_t 4 s18_D4 s18_G5x15 = true := rfl
noncomputable def s18_G5x16 : List StP := [([w2,w5,w52,w82,w86,w101],[19,41,37,39,7,42,8,2,22,1,12,218,3,6,90,16,71,45,34,96]),([w2,w14,w52,w67,w82,w86],[17,8,2,68,19,216,36,12,29,90,16,171,80,1,45,50,3,6,13,15,32]),([w52,w82,w86,w98,w101],[1,170,3,2,5,6,189,12,8,13,14,15,19,37,38,39,16,17,18,29,22,163,44,7,40,41,33,100,54,55,42,198,199]),([w52,w58,0xf0f05000f0f05000,w67,w86,w106],[1,5,49,8,51,7,9,11,50,14,15,16,90,84,169,232,19,21,62,30,101,17,136,131,29]),([w2,w15,w52,w58,w67,w86],[35,17,18,2,28,26,131,29,90,16,1,45,32,31,12,3,6,119,120,88,15,81,22,0]),([w2,w23,w52,w58,w86,w101],[30,7,9,11,19,21,12,103,17,2,79,8,31,1,187,143,29,32,16,3,6,13,23,25,22,43,50,34])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x16_ok : K true s18_T s18_t 4 s18_D4 s18_G5x16 = true := rfl
noncomputable def s18_G5x17 : List StP := [([w2,w52,w82,w86,w101,w113],[19,37,39,7,41,54,1,3,6,8,2,170,22,71,43,187,50,34,197,12,16,0]),([w2,w52,w67,w82,w86,w113],[8,2,68,19,213,50,35,33,17,252,1,3,6,61,16,84,32,106,107,171,80,94,62,63,12]),([w2,w52,w58,w67,w97,w113],[334,2,33,1,144,7,50,101,17,14,354,3,6,32,145,135,61,13,76,62,63,143,146,16,12,0]),([w2,w32,w52,w58,w67,w113],[33,50,61,334,1,144,7,17,14,382,2,5,145,32,12,16,15,63,146,0]),([w33,w52,w58,w67,w86,w101],[8,2,5,1,31,30,7,14,12,29,17,16,233,124,13,15,68,23,25,45,43,141,32,36,0]),([w56,w58,w64,w67,w86,w101],[2,1,121,51,7,9,11,12,13,29,90,16,169,250,19,21,23,25,45,43,31,76,17,88,131]),([w2,w52,w58,w67,w86,w90],[18,17,2,28,26,7,35,1,3,6,32,119,120,50,61,16,84,80,94,62,63,143,146,12]),([w2,w52,w58,w67,w88,w113],[8,2,68,1,151,35,30,33,36,12,3,6,32,119,120,50,61,13,84,94,62,23,25,145,143,16,29,0]),([w2,w52,w58,w66,w86,w113],[7,9,11,19,21,35,30,33,131,1,3,6,32,119,120,50,2,61,16,84,94,62,63,145,143,146,29,0]),([w2,w26,w52,w67,w86,w101],[1,420,252,8,2,7,34,25,28,6,3,31,187,12,43,16,79,140,161,63,143,32,50]),([w2,w58,w67,w86,w95,w101],[1,169,325,7,88,12,8,2,17,31,23,25,121,45,43,79,16,32,13,29,90,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x17_ok : K true s18_T s18_t 4 s18_D4 s18_G5x17 = true := rfl
noncomputable def s18_G5x18 : List StP := [([w52,w82,w86,w101,w110,w113],[1,3,6,8,2,93,19,37,39,170,22,71,54,7,181,53,34,41,12,210,42,0]),([w52,w58,w65,w67,w86,w113],[1,3,6,2,51,35,8,10,11,50,61,16,90,18,149,38,111,94,62,63,7,33,101,17,112,131,12,0]),([w2,w51,w58,w67,w86,w113],[8,2,68,1,151,35,7,50,33,16,311,3,6,32,119,120,61,84,94,62,63,145,143,146,12,0]),([w52,w58,w67,w86,0xffaaf0a0ffaaf0a0,w101],[1,3,6,7,9,31,13,29,15,204,2,8,17,16,19,21,81,22,26,28,141,10,278,12,33,66]),([0x0f0f05000f0f0500,w52,w58,w67,w86,w106],[51,8,5,1,30,14,50,16,49,7,9,11,15,2,17,18,19,21,62,26,28,136,113,33,12]),([w2,w52,w58,w67,w86,w106],[8,273,334,1,169,232,7,14,305,101,17,16,5,49,32,31,120,50,15,2,84,62,143,113,12,0]),([w2,w36,w58,w67,w86,w101],[8,2,1,171,203,11,29,12,17,121,79,13,16,31,23,25,89,49,84,120,34,0]),([w2,w37,w58,w67,w86,w101],[8,2,1,234,7,15,294,442,18,6,3,79,12,16,31,71,89,43,76,143,84,32,50,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x18_ok : K true s18_T s18_t 4 s18_D4 s18_G5x18 = true := rfl
noncomputable def s18_G5x19 : List StP := [([w52,w73,w82,w86,w101],[19,168,37,2,38,39,166,1,3,5,6,171,12,102,13,14,15,16,42,52,163,22,7,29,40,41,198,199,43,53,34,54,36]),([w52,w58,w67,w86,0xffaa0f0affaa0f0a,w101],[1,3,6,7,2,11,12,13,14,273,8,82,16,19,21,23,25,163,164,45,43,10,31,32,29,101,17]),([w52,w58,w67,w86,0xff0ff000ff0ff000,w101],[1,3,6,7,9,11,29,88,15,51,2,17,18,19,21,81,71,22,26,28,141,31,30,146,34,12,35]),([w52,w58,w67,w86,0xfff00f00fff00f00,w101],[1,3,6,7,9,11,12,13,8,2,51,90,16,19,21,23,25,22,45,43,103,30,31,131,32,76,29,252,17]),([w0,w52,w58,w67,w86,w106],[8,273,334,1,169,232,7,14,305,17,5,49,30,31,120,50,15,16,90,84,62,92,113,29,0]),([w2,w37,w58,w67,w86,w113],[68,2,8,1,151,35,7,50,33,18,442,6,3,120,32,119,61,16,94,62,84,145,143,15,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x19_ok : K true s18_T s18_t 4 s18_D4 s18_G5x19 = true := rfl
noncomputable def s18_G5x20 : List StP := [([w2,w23,w52,w58,w86,w113],[30,7,9,11,19,21,35,33,17,32,120,119,1,143,145,16,3,6,50,2,61,146,94,62,160,12,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x20_ok : K true s18_T s18_t 4 s18_D4 s18_G5x20 = true := rfl
noncomputable def s18_G5x21 : List StP := [([w2,w30,w67,w82,w86,w101],[8,2,19,191,29,12,17,1,13,46,16,79,171,80,6,57,49,50]),([w2,w52,w82,w86,w88,w101],[8,41,59,30,40,12,19,54,1,3,6,13,2,90,16,22,45,43,29,171,214,0]),([w2,w30,w52,w82,w86,w101],[38,19,10,40,29,42,2,1,12,16,46,170,5,6,88,15,90,84,85,83,50]),([w2,w52,w82,w86,w97,w101],[19,38,7,65,14,42,1,3,6,13,2,8,82,16,22,187,45,43,12,0]),([w2,w32,w52,w82,w86,w101],[19,211,37,39,7,65,14,42,2,5,1,12,16,197,8,15,90,84,22,45,43,0]),([w2,w52,w75,w82,w86,w101],[19,37,39,41,7,29,42,8,2,47,88,15,90,16,1,12,197,81,22,45,63,0]),([w2,w13,w52,w82,w86,w101],[41,19,37,39,30,29,42,2,8,22,12,16,46,1,3,6,88,15,90,71,43,0]),([w2,w52,w82,w86,w100,w101],[8,41,59,30,40,12,19,17,1,3,6,13,2,90,16,22,45,43,29,106,171,80]),([w2,w20,w52,w82,w86,w101],[41,19,37,39,7,12,70,42,2,170,22,1,29,16,197,3,6,13,8,90,45,43,107,0]),([w2,w24,w52,w67,w86,w101],[1,325,164,47,2,7,14,25,17,6,3,31,187,12,43,16,13,57,32,62]),([w2,w21,w52,w58,w86,w101],[10,7,2,11,19,21,12,14,17,31,8,1,187,29,32,16,82,3,6,13,79,23,25,45,43,143]),([w3,w52,w58,w67,w86,w101],[8,2,5,1,31,30,7,14,12,29,17,124,13,15,90,16,23,25,45,83,141,113,34,0]),([w29,w52,w58,w67,w86,w113],[8,2,35,1,151,7,50,33,17,274,3,6,113,120,61,16,84,94,62,63,145,31,12,0]),([w2,w56,w58,w67,w86,w101],[8,2,1,169,250,7,88,12,17,121,79,13,29,90,16,31,23,25,45,43,120,76,0]),([w2,w26,w52,w67,w86,w113],[1,35,151,8,2,68,7,50,33,28,430,6,3,32,62,94,16,119,120,61,63,145,143,160,25,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x21_ok : K true s18_T s18_t 4 s18_D4 s18_G5x21 = true := rfl
noncomputable def s18_G5x22 : List StP := [([w52,w59,w67,w86,w101,w113],[1,3,6,19,37,39,8,2,157,170,7,22,71,35,43,413,252,41,54,32,144,34,151,12,28,0]),([w52,w59,w67,w86,w97,w101],[1,3,6,19,38,13,2,14,8,28,16,7,22,164,17,43,65,42,32,12,144,148,0]),([w52,w59,w67,w86,w88,w101],[1,3,6,8,41,59,12,13,2,157,16,30,22,35,43,40,31,19,54,32,29,151,137,28])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G5x22_ok : K true s18_T s18_t 4 s18_D4 s18_G5x22 = true := rfl
noncomputable def s18_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s18_G5x0) (BL s18_G5x1)) (BN (BL s18_G5x2) (BL s18_G5x3))) (BN (BN (BL s18_G5x4) (BL s18_G5x5)) (BN (BL s18_G5x6) (BL s18_G5x7)))) (BL s18_G5x8)) (BN (BL s18_G5x9) (BL s18_G5x10))) (BN (BN (BN (BN (BN (BL s18_G5x11) (BL s18_G5x12)) (BL s18_G5x13)) (BN (BL s18_G5x14) (BN (BL s18_G5x15) (BL [])))) (BL [])) (BN (BN (BN (BN (BL s18_G5x16) (BL s18_G5x17)) (BL s18_G5x18)) (BN (BL s18_G5x19) (BN (BL s18_G5x20) (BL s18_G5x21)))) (BL s18_G5x22))))
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_G5x0_ok) (LL s18_B s18_W s18_I4 s18_G5x1_ok)) (LN (LL s18_B s18_W s18_I4 s18_G5x2_ok) (LL s18_B s18_W s18_I4 s18_G5x3_ok))) (LN (LN (LL s18_B s18_W s18_I4 s18_G5x4_ok) (LL s18_B s18_W s18_I4 s18_G5x5_ok)) (LN (LL s18_B s18_W s18_I4 s18_G5x6_ok) (LL s18_B s18_W s18_I4 s18_G5x7_ok)))) (LL s18_B s18_W s18_I4 s18_G5x8_ok)) (LN (LL s18_B s18_W s18_I4 s18_G5x9_ok) (LL s18_B s18_W s18_I4 s18_G5x10_ok))) (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_G5x11_ok) (LL s18_B s18_W s18_I4 s18_G5x12_ok)) (LL s18_B s18_W s18_I4 s18_G5x13_ok)) (LN (LL s18_B s18_W s18_I4 s18_G5x14_ok) (LN (LL s18_B s18_W s18_I4 s18_G5x15_ok) levelEmpty))) levelEmpty) (LN (LN (LN (LN (LL s18_B s18_W s18_I4 s18_G5x16_ok) (LL s18_B s18_W s18_I4 s18_G5x17_ok)) (LL s18_B s18_W s18_I4 s18_G5x18_ok)) (LN (LL s18_B s18_W s18_I4 s18_G5x19_ok) (LN (LL s18_B s18_W s18_I4 s18_G5x20_ok) (LL s18_B s18_W s18_I4 s18_G5x21_ok)))) (LL s18_B s18_W s18_I4 s18_G5x22_ok))))
noncomputable def s18_G6x0 : List StP := [([w47,w67,w82,w86,w101],[19,8,165,37,2,38,39,166,6,167,164,12,168,13,169,16,17,170,18,7,29,40,41,171,42,1,44,43,33,34,35,36,0]),([w30,w67,w82,w86,w101],[39,8,38,167,19,2,37,1,165,164,29,172,12,189,13,18,17,46,11,40,41,171,16,42,47,6,49,33,34,35,36,0]),([w43,w52,w67,w82,w86,w101],[2,219,168,38,167,172,12,220,16,17,170,197,37,211,19,8,1,165,3,5,6,88,14,15,7,29,40,22,43,33,34,35,36,0]),([w47,w52,w67,w82,w86,w101],[2,219,168,19,165,38,163,167,5,172,12,220,16,17,170,197,166,3,164,1,88,14,15,169,7,29,40,41,42,189,44,43,33,34,35,36,0]),([w52,w67,w74,w82,w86,w101],[37,211,172,2,38,8,167,1,166,5,12,51,13,14,16,17,18,19,219,10,224,29,41,42,171,163,220,189,197,22,43,33,34,35,36]),([w30,w52,w67,w82,w86,w101],[2,224,172,38,167,19,163,165,1,29,12,189,220,17,46,197,171,164,5,6,88,14,15,16,10,40,41,42,22,83,33,34,35,36,0]),([w48,w52,w67,w82,w86,w101],[2,225,168,19,41,166,211,1,5,164,169,14,226,172,17,35,170,197,8,37,51,38,39,189,13,220,12,16,18,7,227,29,40,42,22,43,34,36]),([w52,w67,w82,w86,w97,w101],[19,38,2,172,1,3,5,6,13,220,14,8,226,16,17,7,228,65,41,189,211,171,42,22,175,164,43,12,225,33,35,66,197,0]),([w8,w52,w67,w82,w86,w101],[8,227,168,19,38,189,1,22,164,14,228,172,35,17,197,2,3,5,6,12,15,220,16,7,225,29,40,41,42,170,43,34,36]),([w32,w52,w67,w82,w86,w101],[2,228,172,19,171,211,5,1,164,169,12,227,17,197,8,37,51,38,39,14,15,220,16,18,7,226,65,41,42,22,177,43,33,35,66,0]),([w49,w52,w67,w82,w86,w101],[8,235,168,19,166,211,1,22,164,12,220,17,236,172,37,2,38,39,3,5,6,13,14,15,68,197,16,7,237,29,40,41,45,46,43,50,34,36,0]),([w52,w67,w82,w86,w101,w108],[19,8,38,51,1,170,5,172,12,14,189,68,197,17,2,236,7,243,29,40,41,82,42,22,83,164,33,34,35,220,16,235]),([w1,w52,w67,w82,w86,w101],[2,237,168,19,38,166,211,1,5,164,12,14,220,17,243,172,8,51,16,18,197,7,235,29,40,41,170,22,45,46,43,50,34,36,0]),([w35,w52,w67,w82,w86,w101],[8,243,172,19,171,211,1,44,164,12,34,189,220,16,237,170,37,2,38,39,3,5,6,13,14,15,17,18,197,7,236,29,40,41,82,42,22,83,33,35,0]),([w52,w61,w67,w82,w86,w101],[8,168,2,172,19,37,38,39,1,166,3,5,6,189,29,88,14,15,16,17,18,41,246,220,12,247,35,197,7,209,40,211,42,22,81,34,71,43,0]),([w52,w67,w82,w86,w100,w101],[8,41,2,59,171,1,3,5,6,12,13,168,172,16,17,18,30,248,40,220,211,19,247,22,163,43,29,246,33,76,35,36,197,0]),([w11,w52,w67,w82,w86,w101],[2,168,51,172,19,209,220,249,12,248,211,35,197,17,8,41,59,166,1,3,5,6,29,88,14,15,16,18,30,246,70,22,81,34,71,43,0]),([w20,w52,w67,w82,w86,w101],[2,168,172,220,41,248,22,163,1,247,29,209,17,197,19,8,37,38,39,169,3,5,6,189,12,13,16,18,7,70,211,42,171,43,33,76,35,36,0]),([w18,w52,w67,w82,w86,w101],[8,165,168,38,224,172,1,163,5,219,12,14,220,17,82,170,197,19,2,39,211,171,51,13,16,18,7,29,40,166,22,43,33,34,35,36,0]),([w28,w52,w67,w82,w86,w101],[2,224,172,19,165,29,12,189,220,17,197,8,38,39,211,1,166,3,5,6,167,88,14,15,16,10,41,42,22,43,33,34,35,36,0]),([w52,w67,w75,w82,w86,w101],[19,8,37,2,38,39,168,172,164,189,22,47,29,88,14,15,16,17,18,209,41,163,246,7,171,220,42,1,12,247,35,197,81,0]),([w13,w52,w67,w82,w86,w101],[2,168,8,172,41,246,19,163,209,22,220,12,248,164,35,197,17,169,37,38,39,1,3,5,6,29,88,14,15,16,18,30,171,42,71,44,43,0]),([w43,w58,w67,w74,w86,w101],[1,2,114,4,278,279,10,280,273,12,51,13,16,17,18,9,37,211,115,281,116,165,3,5,8,6,22,23,24,25,26,27,28,7,282,29,117,118,119,274,283,33,34,35,36,0]),([w52,w58,w67,w86,w89,w101],[1,2,3,4,5,6,7,278,117,112,11,274,88,51,14,291,228,292,8,226,16,17,18,19,20,293,21,22,163,164,294,26,27,28,30,209,10,295,246,256,105,32,12,296,35,275,277,0]),([w18,w28,w58,w67,w86,w101],[273,278,1,167,3,8,5,6,10,297,12,88,274,14,15,17,90,82,84,298,2,121,4,299,7,300,29,51,13,18,11,39,211,122,123,22,23,24,25,26,27,28,124,16,79,120,33,34,35,36,0]),([w52,0xdcdcdcdcdcdcdcdc,w67,w86,w101],[1,167,3,121,5,273,6,19,8,37,10,11,12,125,14,15,16,17,126,163,7,168,29,22,164,26,27,28,274,40,112,170,31,171,113,211,33,34,35,36]),([w28,w49,w58,w67,w86,w101],[51,278,273,1,2,121,4,309,7,310,29,12,13,311,16,298,68,167,22,8,47,11,31,166,79,274,17,312,39,122,313,123,23,24,25,45,46,43,124,132,50,34,36,0]),([w52,w58,w67,0xfaf0faf0faf0faf0,w86,w101],[1,2,5,4,117,8,278,112,222,224,296,167,12,13,317,16,17,18,97,41,166,318,163,22,23,24,25,26,27,28,7,319,136,276,29,113,320,248,246,321,277,275,33,34,35,36]),([0x50f050f050f050f0,w52,w58,w67,w86,w101],[2,292,8,224,51,167,291,1,163,164,322,211,7,323,278,29,230,12,248,246,324,35,277,17,275,3,5,6,112,124,13,276,14,15,16,18,274,97,41,22,23,24,25,26,27,28,113,34,36]),([w24,w52,w67,w86,w101],[1,4,228,6,5,2,3,273,7,164,10,325,25,22,14,12,326,28,27,17,26,47,37,13,16,126,327,40,30,274,328,31,171,32,33,71,35,137,0]),([w1,w58,w67,w86,w97,w101],[1,2,3,4,5,6,7,278,10,13,14,276,273,17,329,19,20,330,21,22,51,8,47,16,45,46,43,136,30,331,274,31,32,275,12,332,277,18,0]),([w43,w58,w67,w86,w97,w101],[1,2,114,4,278,339,10,221,273,13,88,276,51,16,17,275,7,19,20,340,21,22,48,165,8,47,26,27,28,30,274,9,171,105,32,12,341,33,35,66,283,0]),([w52,w58,w67,w97,w100,w101],[13,1,140,142,5,125,30,136,139,317,8,343,88,294,14,16,17,331,65,344,12,345,23,24,25,22,26,27,28,141,211,7,276,346,105,32,174,29,76,36,0]),([w52,w58,w63,w67,w86,w101],[1,2,3,4,5,6,8,165,347,219,230,7,9,273,13,29,14,15,16,17,163,164,211,223,19,20,21,22,81,34,71,26,27,28,10,348,209,174,12,292,247,274,277,141,33,35,66,0]),([w21,w52,w58,w67,w86,w101],[2,219,250,273,321,8,165,171,163,256,1,164,10,295,12,247,14,293,296,29,209,17,277,82,3,4,5,6,7,11,51,13,16,18,19,20,21,22,23,24,25,26,27,28,274,33,76,35,36,0]),([w52,w58,w67,w71,w86,w101],[1,2,5,4,30,8,273,124,165,295,219,365,12,13,14,15,16,17,18,171,366,163,22,23,24,25,26,27,28,7,321,141,276,105,32,367,248,29,246,319,277,33,76,35,36,0]),([w46,w52,w58,w67,w86,w101],[8,165,51,370,2,348,219,1,163,164,371,211,7,230,273,12,323,29,248,246,176,276,16,277,17,3,5,6,30,117,88,14,15,166,18,22,81,34,71,26,27,28,143,105,32,33,35,66,0]),([w32,w49,w58,w67,w86,w101],[278,273,6,2,5,1,4,3,7,30,166,12,372,16,333,68,51,22,8,47,31,79,15,311,18,373,19,20,374,21,45,46,43,138,331,32,61,0]),([w32,w52,w58,w67,w100,w101],[13,345,317,12,5,23,24,1,25,141,136,30,211,29,305,17,101,76,36,51,8,138,14,15,16,331,18,65,377,22,26,27,28,7,276,378,105,32,0]),([w1,w52,w58,w67,w86,w100,w101],[2,1,5,30,112,12,294,276,278,17,331,8,51,16,18,41,23,25,22,45,43,141,7,72,32,29,101,36,305,277,0]),([w52,0xecececececececec,w67,w86,w101],[1,165,3,114,5,278,6,7,8,9,38,172,39,12,140,14,15,16,17,127,19,163,10,22,164,23,24,25,43,29,189,30,171,211,275,42,105,32,33,34,35,36]),([w52,w58,w67,w91,w101],[13,1,174,140,142,5,125,7,8,9,136,317,278,139,12,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,211,294,10,274,275,105,32,34,36,0]),([w41,w52,w58,w67,w101],[12,8,278,13,14,276,342,15,22,176,23,24,1,25,7,29,30,17,50,34,36,51,3,5,6,9,10,11,16,18,274,19,20,21,26,27,28,275,31,32,0]),([w52,w58,w67,w86,w91,w101],[1,2,3,4,5,6,7,8,9,112,124,13,278,317,222,228,296,226,16,17,19,20,174,21,22,163,26,27,28,274,136,30,294,223,248,10,348,247,105,32,12,292,33,275,35,66,277,0]),([w43,w52,w58,w67,w86,w100,w101],[2,1,171,248,112,12,294,276,274,16,17,3,6,117,30,8,273,278,23,25,22,26,28,141,7,32,29,33,36,0]),([w52,w67,0xfcccfcccfcccfccc,w86,w101],[7,8,274,9,2,10,11,1,51,164,3,5,6,23,276,125,14,15,16,17,18,209,19,20,163,21,29,141,41,211,31,171,22,12,26,27,28,144,34,35]),([w52,w58,w61,w67,w100,w101],[1,2,3,4,5,6,12,8,13,317,141,138,136,139,29,88,14,15,16,17,18,23,276,24,414,25,40,152,211,415,22,81,34,71,26,27,28,30,416,171,33,76,35,36,7,417,153,145,0]),([w11,w52,w58,w67,w100,w101],[12,2,51,317,13,1,25,24,294,23,416,141,414,276,163,248,246,35,36,76,17,33,3,4,5,6,30,8,117,112,124,29,88,14,15,16,18,41,211,418,22,81,34,71,26,27,28,103,419,105,32]),([w52,w60,w67,w86,w101],[1,2,164,3,4,5,6,19,8,211,37,38,189,166,39,25,220,140,14,15,16,17,18,30,246,163,7,12,22,29,35,43,40,294,42,105,171,32,34,137]),([w11,w52,w60,w67,w86,w101],[2,294,51,189,305,163,246,19,220,25,35,17,331,1,3,4,5,6,30,8,117,112,124,29,88,14,15,16,18,41,22,81,34,71,43,103,211,105,32]),([w52,w58,w67,w86,w101,w102],[1,2,3,4,5,6,30,8,117,112,124,29,88,14,15,166,17,18,278,273,41,425,22,81,34,71,26,27,28,163,31,76,103,131,211,426,198,7,413,255,294,36,12,264,420,265,421,35,410,0]),([0x000000f0000000f0,w52,w58,w67,w86,w101],[2,278,273,294,1,163,164,410,7,261,12,424,17,425,3,4,5,6,30,8,117,112,124,29,88,14,15,16,68,35,41,211,22,81,34,71,149,150,43,31,76,103,32,33]),([w11,w20,w52,w58,w67,w101],[276,211,12,2,51,342,13,1,25,24,23,427,7,428,35,36,76,17,33,29,88,14,15,22,81,34,71,30,418,50,3,4,5,6,143,8,103,95,16,18,70,154,419,26,27,28,0]),([w56,w58,w67,w86,w101],[2,250,1,4,121,273,7,8,9,10,11,12,13,88,29,16,17,18,19,20,21,22,23,24,25,26,27,28,276,124,31,171,120,33,76,35,36,0]),([w45,w58,w67,w86,w101],[1,2,251,114,4,22,7,8,278,9,10,11,12,13,16,17,18,19,20,21,23,24,25,26,27,28,29,276,30,275,31,32,33,34,35,36,0]),([w52,w58,w67,w86,w99,w101],[1,2,3,4,5,6,7,8,9,10,11,76,275,278,273,16,68,35,19,20,432,21,22,156,163,149,150,43,211,30,294,261,248,410,247,131,105,32,12,277,272,33,433,271,17,265,434,0]),([w52,w58,w67,w86,w88,w101],[1,2,3,4,5,6,30,8,117,112,124,12,13,294,305,278,273,16,68,35,41,424,22,23,24,25,163,149,150,43,141,31,211,260,248,7,272,247,32,29,410,36,331,17,264,420,422,266,0]),([w37,w58,w67,w86,w101,w113],[6,2,5,1,4,3,7,8,30,314,34,35,274,68,242,19,20,234,21,22,76,71,149,150,43,294,331,31,32,33,333,442,15,18,0]),([w52,w58,w66,w67,w86,w101],[1,2,3,4,5,6,8,278,273,7,9,10,11,29,88,14,15,16,68,35,163,164,211,261,19,20,21,22,81,34,71,149,150,43,30,410,294,209,76,432,12,272,247,212,409,17,413,255,141,131,33,0]),([w23,w52,w58,w67,w86,w101,w113],[2,8,271,1,30,76,34,35,276,213,261,3,6,7,9,11,68,19,21,22,71,149,43,254,171,294,33,12,17,0]),([w52,w58,w62,w67,w86,w101],[1,2,3,4,5,6,8,278,273,275,31,79,12,13,14,15,16,68,35,163,164,211,260,22,23,24,25,149,150,43,7,272,277,29,209,424,410,247,17,269,198,199,450,294,34,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x0_ok : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
noncomputable def s18_G6x1 : List StP := [([w34,w52,w58,w67,w101],[12,8,278,13,14,2,384,15,22,240,23,24,1,25,7,29,276,30,17,33,34,36,3,4,5,6,9,10,11,16,18,19,20,21,26,27,28,277,31,32,0]),([w9,w58,w67,w86,w101],[1,2,268,3,4,5,6,7,8,278,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,276,30,277,31,32,33,34,36,0]),([w51,w58,w67,w86,w101],[1,2,242,3,4,5,6,7,8,278,117,112,124,12,15,16,68,35,18,19,20,21,22,23,24,25,149,150,43,29,311,30,294,447,31,275,32,33,34,36,0]),([w52,w58,w67,w96,w101],[1,2,229,3,4,5,6,7,278,9,10,314,11,12,13,14,15,16,33,277,19,20,21,23,24,25,133,22,134,43,29,166,30,294,31,32,34,36,0]),([w52,w58,w67,w86,w96,w101],[1,2,3,4,5,6,7,278,9,10,11,274,314,311,242,228,359,8,226,16,68,277,35,19,20,229,21,22,163,164,294,149,150,43,30,211,171,31,32,12,389,33,390,271,17,265,391,0]),([w52,w58,w67,w86,w87,w101],[1,2,3,4,5,6,7,8,10,13,278,14,400,228,389,226,16,68,35,18,19,20,358,21,22,163,149,150,43,136,30,294,274,211,171,31,32,12,359,275,66,17,264,360,357,266,0]),([w2,w52,w58,w67,w84,w86,w101],[8,2,1,169,431,7,424,276,12,211,17,3,6,79,275,13,90,16,31,22,23,25,45,43,105,32,29,214,0]),([w26,w52,w67,w86,w101,w113],[1,4,6,5,2,3,7,30,71,22,34,76,150,43,35,149,163,271,8,9,10,11,294,305,68,328,429,331,31,32,171,33,383,430,25,28,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x1_ok : K true s18_T s18_t 5 s18_D5 s18_G6x1 = true := rfl
noncomputable def s18_G6x2 : List StP := [([w5,w52,w67,w82,w86,w101],[8,168,2,172,19,220,41,171,211,22,1,164,169,12,264,35,271,37,38,39,3,5,6,189,34,16,17,18,7,265,76,42,71,36,197,0]),([w14,w52,w67,w82,w86,w101],[2,168,8,172,19,197,171,211,1,22,164,34,271,17,264,220,37,38,39,170,3,5,6,12,13,14,15,68,35,7,266,29,40,41,54,43,36,0]),([w52,w58,w67,w86,w104],[18,1,258,127,128,5,126,129,8,72,273,10,11,12,88,14,274,2,16,17,38,110,111,22,23,24,25,26,27,28,29,112,211,31,7,301,275,35,66,0]),([w52,w58,w67,w86,w101,w104],[1,51,3,8,5,6,105,10,11,12,88,273,14,274,15,298,18,2,237,290,235,203,38,110,258,111,22,23,24,25,163,29,112,275,31,211,307,198,7,308,255,34,36,276,17,286,0]),([w52,w58,w67,w86,w106],[1,51,232,5,8,49,7,273,9,10,11,50,14,15,276,2,16,17,18,19,20,21,22,62,26,27,28,136,30,101,33,35,12,334,0]),([w52,w58,w67,w86,w101,w106],[1,51,5,8,7,9,10,11,34,14,273,15,276,333,2,237,360,235,234,19,20,232,21,22,71,43,163,136,30,76,275,31,32,211,171,50,368,271,12,369,266,17,356,0]),([w52,w58,w67,w72,w86,w101],[1,2,3,4,5,6,105,275,273,79,8,165,290,219,203,12,51,13,14,15,17,18,171,406,163,44,22,23,24,25,26,27,28,7,388,29,274,82,277,276,407,198,16,199,386,33,34,35,36,0]),([w7,w52,w58,w67,w86,w101],[8,278,2,273,22,163,1,422,31,199,30,423,7,412,212,34,265,12,424,29,410,264,17,420,294,3,4,5,6,117,112,124,13,331,16,90,82,41,23,24,25,45,46,141,171,0]),([w36,w58,w67,w86,w101],[1,2,203,121,4,44,11,8,273,105,7,29,12,13,18,17,39,122,123,22,23,24,25,26,27,28,274,124,84,298,31,120,33,34,35,36,0]),([w15,w52,w58,w67,w86,w101],[2,278,8,273,1,163,22,421,30,246,31,257,7,434,209,12,420,294,35,266,17,425,410,264,3,4,5,6,117,112,124,29,88,14,15,305,18,41,81,26,27,28,103,171,131,331,32,0]),([w52,w58,w67,w86,w90,w101],[1,2,3,4,5,6,7,8,9,10,11,34,275,51,278,273,277,17,18,19,20,262,21,22,71,163,164,294,26,27,28,30,171,209,420,246,254,105,32,12,434,35,443,271,265,272,0]),([w37,w58,w67,w86,w101],[6,2,5,234,1,4,3,7,8,273,30,15,34,12,18,19,20,21,22,71,127,128,126,442,138,76,274,84,333,31,32,33,35,69,0]),([w23,w52,w58,w67,w86,w101],[2,278,8,273,163,254,1,164,171,30,420,294,12,247,34,262,434,29,209,17,255,252,412,16,212,3,4,5,6,7,9,10,11,13,18,19,20,21,22,23,24,25,26,27,28,103,146,33,35,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x2_ok : K true s18_T s18_t 5 s18_D5 s18_G6x2 = true := rfl
noncomputable def s18_G6x3 : List StP := [([w52,w67,w78,w82,w86,w101],[19,8,37,2,38,39,168,172,1,164,3,5,6,12,13,14,15,16,90,82,212,163,199,197,7,29,40,41,171,22,220,34,17,255,45,0]),([w4,w52,w67,w82,w86,w101],[8,168,2,172,199,19,163,212,1,197,29,220,12,17,198,164,37,38,39,44,22,47,13,14,15,16,90,82,31,40,41,171,43,34,0]),([w2,w52,w58,w67,w86,w101,w110],[8,2,1,171,198,206,29,12,3,6,79,13,15,275,31,23,25,22,277,439,34,0]),([w51,w58,w67,w86,w101,w113],[1,2,3,4,5,6,7,8,117,112,124,34,275,334,68,35,234,274,19,20,242,21,22,76,71,149,150,43,294,30,31,32,166,33,447,311,12,16,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x3_ok : K true s18_T s18_t 5 s18_D5 s18_G6x3 = true := rfl
noncomputable def s18_G6x4 : List StP := [([w52,w67,w82,w83,w86,w101],[19,8,37,2,38,39,1,170,3,5,6,189,168,220,172,12,13,14,15,16,17,18,7,264,171,211,29,40,41,42,197,44,164,169,22,34,265,35,266,33,0]),([w52,w67,w82,w86,w101,w113],[19,8,37,2,38,39,1,3,5,6,34,68,35,168,172,7,271,41,76,54,211,171,22,71,43,164,33,197,220,12,266,17,265,0]),([0x0000fafa0000fafa,w52,w58,w67,w86,w101],[8,235,2,285,286,237,1,163,5,287,31,199,10,288,7,289,212,29,276,12,274,17,290,273,4,9,105,13,14,16,38,166,110,111,22,23,24,25,45,46,43,112,32,275,50,34]),([w52,w57,w58,w67,w86],[2,16,273,17,8,18,1,259,3,4,5,6,7,9,10,11,12,13,14,15,26,27,22,28,306,31,277,113,33,35,34,19,20,21,23,24,25,29,274,30,0]),([w52,w58,w67,w97,w101,w113],[1,2,3,4,5,6,7,275,10,314,8,349,33,13,14,19,20,350,21,76,351,34,71,133,22,134,43,294,31,32,136,30,50,277,229,12,17,276,352,0]),([w6,w52,w58,w67,w86,w101],[8,235,2,355,356,237,22,163,1,357,7,211,10,171,34,265,14,358,12,359,264,17,360,273,3,4,5,6,13,16,18,19,20,21,71,45,46,136,30,76,31,275,274,36,0]),([w52,w53,w58,w67,w86],[2,16,273,17,8,18,1,233,3,4,5,6,7,9,10,11,12,13,14,15,26,27,22,28,277,31,113,364,33,35,276,19,20,21,23,24,25,29,30,0]),([w32,w52,w58,w67,w101,w113],[2,351,314,5,76,1,34,7,30,33,50,277,12,275,51,8,9,10,11,61,333,278,14,15,19,20,379,21,133,22,134,43,305,31,32,136,17,276,380,0]),([w49,w52,w58,w67,w86,w113],[8,395,334,1,35,149,150,22,83,7,31,113,33,50,276,17,274,2,3,4,5,6,9,10,11,314,61,311,16,273,19,20,396,21,101,62,46,63,305,30,12,277,397,0]),([w1,w52,w58,w67,w86,w113],[2,403,334,1,35,5,150,7,10,50,33,276,17,16,273,232,51,8,49,274,314,18,19,20,404,21,22,101,62,46,63,305,30,12,277,405,0]),([w44,w52,w58,w67,w86,w101],[8,165,2,285,286,219,1,163,164,245,211,7,244,273,29,276,12,274,16,238,17,198,199,408,3,4,5,6,105,13,14,15,18,22,23,24,25,26,27,28,277,32,33,34,35,0]),([w52,w58,w67,w86,w101,0xfffffff0fffffff0],[1,2,3,4,5,6,30,8,117,112,124,12,13,294,305,17,18,278,273,41,171,420,22,23,24,25,26,27,28,163,164,141,31,34,131,32,7,254,33,35,36,29,421,16,422]),([w58,w67,w86,w94,w101],[7,1,267,19,20,21,12,22,23,24,25,2,3,5,4,6,17,26,27,28,29,276,30,8,273,9,10,11,16,277,31,119,13,14,15,33,68,18,0]),([w52,w58,w66,w67,w86,w101,w113],[1,3,6,8,2,7,9,11,68,166,271,19,21,22,71,149,43,261,30,34,76,213,35,276,254,294,33,29,16,0]),([w52,w58,w67,w69,w86,w101],[1,2,3,4,5,6,8,275,31,79,278,273,171,12,13,14,15,277,17,18,257,163,22,23,24,25,26,27,28,7,434,29,294,131,209,420,421,247,253,198,16,199,445,33,76,35,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x4_ok : K true s18_T s18_t 5 s18_D5 s18_G6x4 = true := rfl
noncomputable def s18_G6x5 : List StP := [([w26,w52,w67,w86,w101],[1,4,164,6,5,2,3,7,30,25,22,271,76,12,28,43,35,17,8,328,9,10,429,11,430,140,63,383,126,34,40,294,42,31,171,32,33,137,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x5_ok : K true s18_T s18_t 5 s18_D5 s18_G6x5 = true := rfl
noncomputable def s18_G6x6 : List StP := [([w52,w58,w67,w85,w86,w101,w110],[1,3,6,8,2,79,29,88,15,17,18,274,31,44,81,22,26,28,105,131,7,12,35,421,171,276,16,0]),([w2,w52,w59,w67,w86,w101],[8,170,2,166,211,163,199,19,197,29,12,169,28,171,1,51,3,5,6,105,31,79,13,14,15,16,90,82,187,22,45,46,43,32,50,34,0]),([w2,w52,w58,w67,w86,w110],[18,301,8,17,2,1,28,27,211,26,205,131,206,277,36,29,12,35,163,198,199,3,4,5,6,105,31,79,13,14,15,16,166,82,84,171,207,22,23,24,25,45,46,43,32,439,0]),([w2,w22,w52,w58,w67,w86],[277,211,18,306,8,17,2,1,28,27,26,440,7,441,36,29,12,35,16,90,82,45,46,22,43,31,207,50,34,3,4,5,6,32,119,113,120,13,14,15,80,159,439,23,24,25,146,0]),([w52,w58,w64,w67,w86,w110],[1,2,3,4,5,6,301,17,51,18,129,8,72,131,12,13,14,15,16,275,82,84,171,26,277,27,206,28,42,211,435,22,23,24,25,45,46,43,31,205,33,35,76,36,130,29,155,7,436,331,0]),([w50,w58,w67,w86,w101,w110],[1,2,114,4,22,8,105,31,79,12,13,275,301,17,18,203,171,204,23,24,25,26,27,28,29,131,283,166,7,33,34,35,36,16,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x6_ok : K true s18_T s18_t 5 s18_D5 s18_G6x6 = true := rfl
noncomputable def s18_G6x7 : List StP := [([w52,w58,w67,w86,w103],[1,2,252,3,4,5,6,7,8,274,9,10,11,12,276,13,61,16,17,18,19,20,21,22,23,24,25,26,27,28,50,32,171,33,35,36,0]),([w52,w58,w67,w86,w101,w103],[1,2,3,4,5,6,7,8,9,10,11,12,13,274,276,278,273,19,20,252,21,22,23,24,25,43,163,164,34,105,103,31,171,32,212,30,420,199,254,50,431,271,29,413,266,17,412,0]),([w36,w58,w67,w86,w101,w110],[1,2,121,4,44,79,8,31,105,29,12,13,18,17,204,275,171,203,22,23,24,25,26,27,28,131,298,11,33,34,35,36,274,305,84,0]),([w5,w52,w58,w67,w86,w101,w110],[8,2,22,1,31,171,331,12,35,413,420,412,425,3,6,79,17,18,275,274,71,26,28,76,143,131,7,34,36,276,16,0]),([w15,w52,w58,w67,w86,w101,w110],[2,8,1,22,105,31,12,35,17,411,3,6,79,29,88,15,18,305,81,26,28,131,30,294,171,0]),([w50,w58,w67,w86,w101],[1,2,204,114,4,22,7,8,278,31,11,12,13,16,17,18,19,20,21,23,24,25,26,27,28,29,166,30,171,283,32,275,33,34,35,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x7_ok : K true s18_T s18_t 5 s18_D5 s18_G6x7 = true := rfl
noncomputable def s18_G6x8 : List StP := [([w36,w52,w58,w67,w86,w101,w110],[2,1,44,31,105,29,12,17,202,204,3,6,88,15,275,273,23,25,26,28,22,131,10,33,36,82,0]),([w2,w52,w58,w67,w86,w97,w101],[278,2,273,1,228,7,14,294,276,211,17,3,6,105,31,13,8,82,16,22,199,45,43,32,12,0]),([w2,w32,w52,w58,w67,w86,w101],[273,211,8,278,1,169,226,7,14,305,276,17,2,5,31,105,12,16,277,79,15,90,84,22,45,43,32,0]),([w22,w52,w58,w61,w67,w86,w101],[2,8,1,22,31,29,34,16,3,6,7,9,11,88,15,17,18,171,255,19,21,81,71,26,28,30,12,35,141,146,0]),([w2,w52,w58,w67,w86,w100,w101],[8,2,1,171,248,30,76,12,17,3,6,13,90,16,105,23,25,22,45,43,153,31,32,29,277,0]),([w2,w20,w52,w58,w67,w86,w101],[331,8,2,1,169,247,7,76,12,17,275,22,105,29,16,277,3,6,79,13,90,31,23,25,45,43,143,146,0]),([w2,w52,w58,w67,w86,w88,w101],[8,2,1,424,30,211,294,12,431,35,3,6,79,13,90,16,31,23,25,22,45,43,105,32,29,171,214,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x8_ok : K true s18_T s18_t 5 s18_D5 s18_G6x8 = true := rfl
noncomputable def s18_G6x9 : List StP := [([w2,w5,w52,w58,w67,w86,w101],[413,422,410,412,8,2,1,169,265,7,34,331,276,17,22,31,211,12,218,3,6,79,90,16,71,45,76,143,146,96,0]),([w52,w58,w67,0xf0f0fff0f0f0fff0,w86,w101],[1,2,3,4,5,6,30,8,117,112,124,278,273,12,13,274,276,16,17,18,41,171,423,22,163,23,24,25,26,27,28,7,412,141,34,32,331,448,248,29,246,445,212,420,422,255,33,35,36]),([w2,w52,w82,w86,w101],[19,8,170,37,38,2,166,39,211,7,212,208,29,40,41,12,42,198,1,3,5,187,6,13,14,15,16,197,90,82,22,45,46,43,199,50,34,0]),([w52,w64,w67,w82,w86,w101],[2,168,51,172,19,8,37,38,39,1,170,3,5,6,12,13,14,15,16,90,82,199,197,220,76,17,255,7,212,29,40,41,42,211,22,45,46,43,50,34,0]),([w2,w52,w58,w67,w86,w101,w113],[8,2,1,271,7,34,294,276,35,413,420,410,252,3,6,79,275,31,22,71,43,199,76,143,277,32,211,50,12,16,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x9_ok : K true s18_T s18_t 5 s18_D5 s18_G6x9 = true := rfl
noncomputable def s18_G6x10 : List StP := [([w52,w82,w86,w101,w110],[1,170,3,2,5,181,6,12,8,13,14,15,197,42,52,19,37,38,171,39,29,22,198,163,7,53,34,54,55,40,41,16,199,0]),([w52,w67,w82,w86,w101,w110],[8,170,2,171,1,3,5,6,12,13,14,15,166,17,18,168,172,31,198,29,42,197,211,19,255,22,163,33,34,35,36,220,16,199,0]),([w28,w52,w58,w67,w86,w101,w110],[2,1,171,198,105,29,12,17,277,275,3,6,8,31,79,88,15,166,278,273,23,25,26,28,22,131,10,33,36,16,0]),([w52,w58,w67,w86,w97,w101,w110],[1,3,6,105,2,31,13,14,8,17,278,273,22,198,171,26,28,131,7,12,33,66,294,276,277,16,0]),([w32,w52,w58,w67,w86,w101,w110],[2,5,1,31,105,12,17,277,273,171,8,79,14,15,18,278,22,26,28,131,7,33,66,305,276,16,0]),([w52,w58,w67,w73,w86,w101],[1,2,3,4,5,6,118,278,31,166,204,224,289,8,167,12,51,13,14,15,16,17,18,385,163,22,23,24,25,26,27,28,7,386,29,97,131,277,276,294,387,198,199,388,33,34,35,36,0]),([w49,w52,w58,w67,w86,w110],[18,200,301,17,1,26,27,22,28,131,72,31,211,12,33,35,82,2,3,4,5,6,132,166,13,14,15,16,273,393,23,24,25,45,46,43,130,29,7,277,394,305,0]),([w52,w58,w67,0xf0f0fafaf0f0fafa,w86,w101],[1,2,5,4,9,8,278,10,398,224,386,167,12,13,14,16,17,18,38,166,110,288,111,163,22,23,24,25,26,27,28,7,289,29,112,275,113,276,294,212,290,287,255,33,34,35,36]),([w1,w52,w58,w67,w86,w110],[2,202,301,17,1,28,27,5,26,31,131,211,12,66,35,14,16,273,258,18,127,128,126,129,8,72,79,84,166,401,22,23,24,25,45,46,43,130,29,7,277,402,305,0]),([w52,w58,w67,w86,w101,w109],[1,2,3,4,5,6,7,8,9,10,11,29,88,14,15,274,68,35,278,273,19,20,409,21,22,81,34,71,149,150,163,141,105,76,211,31,261,198,30,410,255,276,33,411,271,12,412,266,17,413,0]),([w52,w58,w61,w67,w86,w101,w110],[1,3,6,8,2,79,29,88,15,17,18,166,274,171,198,31,81,71,26,28,22,105,12,35,331,153,131,7,34,16,0]),([w11,w52,w58,w67,w86,w101,w110],[2,51,1,171,198,31,12,35,17,3,6,8,29,88,15,18,166,274,105,81,71,26,28,22,143,155,30,34,16,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x10_ok : K true s18_T s18_t 5 s18_D5 s18_G6x10 = true := rfl
noncomputable def s18_G6x11 : List StP := [([w52,w59,w67,w86,w101],[1,51,164,3,2,5,6,19,8,170,37,38,166,39,211,12,13,14,15,169,16,197,28,126,31,199,163,7,29,22,17,43,40,41,171,42,32,144,34,151,137,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x11_ok : K true s18_T s18_t 5 s18_D5 s18_G6x11 = true := rfl
noncomputable def s18_G6x12 : List StP := [([w52,w58,w67,w68,w86],[1,2,253,3,4,5,6,7,8,274,9,10,11,16,277,17,18,12,276,13,14,15,19,20,21,26,22,27,28,23,24,25,31,32,29,30,33,35,76,36,0]),([w2,w14,w52,w58,w67,w86],[17,277,8,364,2,35,68,1,151,150,263,7,216,36,276,29,12,16,90,82,45,46,22,32,31,171,50,218,3,4,5,6,119,113,120,13,14,15,214,23,24,25,0]),([w52,w58,w67,w86,w98,w101],[1,2,3,4,5,6,8,105,97,12,13,14,15,278,273,16,17,18,171,444,22,23,24,25,163,44,26,27,28,29,276,7,445,155,277,411,248,412,246,33,76,35,36,433,198,199,434,0]),([w52,w58,w67,w86,w101,w110,w113],[1,3,6,8,2,79,68,275,274,31,22,71,149,35,198,171,76,143,155,7,33,34,276,294,12,210,17,409,420,410,412,0]),([w29,w52,w58,w67,w86,w101],[8,308,2,224,167,392,1,163,164,241,211,7,238,278,29,276,12,294,17,244,16,198,199,259,277,3,4,5,6,31,79,13,14,15,68,82,22,23,24,25,45,46,43,97,113,50,34,36,0]),([w20,w52,w58,w64,w67,w86,w101],[2,275,22,1,30,29,16,277,3,6,51,7,9,11,12,13,8,90,169,247,19,21,23,25,45,43,31,76,17,103,131,0]),([w2,w52,w58,w67,w86,w113],[8,334,2,35,68,1,151,150,210,7,213,277,50,276,33,17,16,171,252,3,4,5,6,32,119,113,120,61,82,84,218,94,22,76,62,46,63,145,31,143,146,12,214,0]),([w52,w58,0xf0f000f0f0f000f0,w67,w86,w101],[1,2,3,4,5,6,278,51,273,30,8,117,112,124,29,88,14,15,16,17,18,163,164,211,426,41,22,81,34,71,26,27,28,7,413,276,12,269,248,76,246,449,212,425,35,410,255,103,331,50,36])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x12_ok : K true s18_T s18_t 5 s18_D5 s18_G6x12 = true := rfl
noncomputable def s18_G6x13 : List StP := [([w52,w58,w65,w67,w86,w101],[1,51,3,8,5,6,2,238,224,399,167,278,10,11,12,88,14,15,16,90,82,18,298,163,164,211,307,38,110,111,22,23,24,25,45,46,43,7,308,29,276,294,212,258,17,286,255,275,112,131,50,34,36,0]),([w2,w52,w67,w82,w86,w101],[8,168,2,172,19,212,197,208,29,220,12,211,17,198,170,166,1,3,5,6,13,14,15,16,90,82,31,199,80,22,45,46,43,50,34,0]),([w22,w52,w67,w82,w86,w101],[2,168,8,172,198,197,1,163,22,255,12,220,34,16,212,19,37,38,39,170,3,5,6,171,13,14,15,17,18,7,29,40,41,80,211,33,35,36,0]),([w52,w58,w64,w67,w86,w113],[1,2,3,4,5,6,334,68,51,35,7,8,9,10,11,50,275,61,16,82,84,331,149,277,150,213,19,20,437,21,94,22,76,62,46,63,32,210,33,276,17,30,131,171,12,438,0]),([w12,w52,w58,w67,w86,w101],[8,278,2,273,1,163,164,446,211,7,269,276,29,413,12,248,246,431,35,272,16,17,198,199,443,3,4,5,6,105,97,13,14,15,18,22,23,24,25,26,27,28,277,32,33,34,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x13_ok : K true s18_T s18_t 5 s18_D5 s18_G6x13 = true := rfl
noncomputable def s18_G6x14 : List StP := [([w52,w67,0xfcfcccccfcfccccc,w86,w101],[7,8,275,9,2,10,11,1,164,3,4,5,6,12,13,14,15,16,277,26,127,212,19,20,163,21,29,211,30,171,169,131,22,23,24,25,17,133,34,149,147])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G6x14_ok : K true s18_T s18_t 5 s18_D5 s18_G6x14 = true := rfl
noncomputable def s18_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s18_G6x0) (BL [])) (BL s18_G6x1)) (BN (BN (BL s18_G6x2) (BL s18_G6x3)) (BN (BL s18_G6x4) (BL s18_G6x5)))) (BL [])) (BL s18_G6x6)) (BN (BN (BN (BN (BL s18_G6x7) (BL s18_G6x8)) (BN (BL s18_G6x9) (BN (BL s18_G6x10) (BL [])))) (BL s18_G6x11)) (BN (BN (BL s18_G6x12) (BL s18_G6x13)) (BL s18_G6x14))))
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I5 s18_G6x0_ok) levelEmpty) (LL s18_B s18_W s18_I5 s18_G6x1_ok)) (LN (LN (LL s18_B s18_W s18_I5 s18_G6x2_ok) (LL s18_B s18_W s18_I5 s18_G6x3_ok)) (LN (LL s18_B s18_W s18_I5 s18_G6x4_ok) (LL s18_B s18_W s18_I5 s18_G6x5_ok)))) levelEmpty) (LL s18_B s18_W s18_I5 s18_G6x6_ok)) (LN (LN (LN (LN (LL s18_B s18_W s18_I5 s18_G6x7_ok) (LL s18_B s18_W s18_I5 s18_G6x8_ok)) (LN (LL s18_B s18_W s18_I5 s18_G6x9_ok) (LN (LL s18_B s18_W s18_I5 s18_G6x10_ok) levelEmpty))) (LL s18_B s18_W s18_I5 s18_G6x11_ok)) (LN (LN (LL s18_B s18_W s18_I5 s18_G6x12_ok) (LL s18_B s18_W s18_I5 s18_G6x13_ok)) (LL s18_B s18_W s18_I5 s18_G6x14_ok))))
noncomputable def s18_G7x0 : List StP := [([w52,w67,w82,w86,w101],[19,8,37,2,38,39,1,3,5,164,6,12,13,14,15,16,17,18,7,163,29,40,41,42,22,43,33,34,35,36,0]),([w52,w58,w67,w74,w86,w101],[1,2,224,5,4,9,273,10,8,167,12,51,13,14,16,17,18,38,110,111,163,22,23,24,25,26,27,28,7,219,29,274,112,275,31,171,113,166,276,277,33,34,35,36,0]),([w18,w52,w58,w67,w86,w101],[8,165,278,1,163,219,5,10,224,273,12,14,276,17,82,275,277,2,4,7,11,51,13,16,18,19,20,21,22,23,24,25,26,27,28,29,274,30,171,166,105,32,33,34,35,36,0]),([w28,w52,w58,w67,w86,w101],[2,224,273,1,163,167,7,165,29,12,274,276,17,277,3,8,5,6,10,11,88,14,15,16,38,110,111,22,23,24,25,26,27,28,112,275,31,113,211,33,34,35,36,0]),([w48,w52,w58,w67,w86,w101],[2,225,278,1,163,227,5,7,112,14,226,273,17,35,275,277,51,8,9,10,11,13,276,12,16,18,274,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,36,0]),([w52,w58,w67,w86,w97,w101],[1,2,228,3,4,5,6,7,273,10,13,276,14,8,226,16,17,19,20,21,22,163,26,27,28,136,30,274,275,31,32,12,225,33,35,66,277,0]),([w8,w52,w58,w67,w86,w101],[8,227,278,1,163,225,22,7,10,274,14,228,273,35,17,277,2,3,4,5,6,12,15,276,16,19,20,21,23,24,25,26,27,28,29,30,275,31,32,34,36,0]),([w32,w52,w58,w67,w86,w101],[2,228,273,5,163,226,1,7,30,12,227,17,277,51,8,9,10,11,14,15,276,16,18,19,20,21,22,26,27,28,136,275,31,32,33,35,66,0]),([w49,w52,w58,w67,w86,w101],[8,235,278,1,163,237,22,7,31,12,276,17,236,273,2,3,4,5,6,9,10,11,13,14,15,68,277,16,19,20,21,23,24,25,45,46,43,29,274,30,331,166,32,50,34,36,0]),([w52,w58,w67,w86,w101,w108],[1,51,243,5,8,7,273,10,12,14,274,68,277,17,2,236,19,20,21,22,23,24,25,26,27,28,163,29,30,82,31,275,113,33,34,35,276,16,235,0]),([w1,w52,w58,w67,w86,w101],[2,237,278,1,163,235,5,7,10,12,14,276,17,243,273,51,8,16,18,277,19,20,21,22,23,24,25,45,46,43,29,274,30,166,31,275,32,50,34,36,0]),([w35,w52,w58,w67,w86,w101],[8,243,273,1,163,236,44,7,105,12,34,274,276,16,237,2,3,4,5,6,275,9,10,11,13,14,15,17,18,277,19,20,21,22,23,24,25,26,27,28,29,30,82,31,113,33,35,0]),([w43,w52,w58,w67,w86,w101],[2,219,278,1,163,165,10,167,273,12,276,16,17,275,277,3,8,5,6,9,7,88,14,15,19,20,21,22,23,24,25,26,27,28,29,274,30,211,105,32,33,34,35,36,0]),([w52,w58,w61,w67,w86,w101],[1,2,209,3,4,5,6,8,278,276,273,7,274,9,10,11,29,88,14,15,16,17,18,163,19,20,21,22,81,34,71,26,27,28,30,246,12,247,35,277,141,211,31,0]),([w52,w58,w67,w86,w100,w101],[1,2,248,3,4,5,6,30,8,117,112,274,171,124,12,276,13,278,305,273,294,16,331,17,18,41,22,23,24,25,163,26,27,28,141,7,247,105,32,29,246,33,76,35,36,277,0]),([w11,w52,w58,w67,w86,w101],[2,278,294,51,273,274,305,1,163,246,7,209,276,12,248,35,277,17,331,3,4,5,6,30,8,211,117,112,166,124,29,88,14,15,16,18,41,22,81,34,71,26,27,28,103,105,32,0]),([w20,w52,w58,w67,w86,w101],[2,278,276,273,22,163,247,1,30,248,29,209,17,277,3,4,5,6,7,8,274,9,10,11,12,13,16,18,19,20,21,23,24,25,26,27,28,103,31,171,33,76,35,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G7x0_ok : K true s18_T s18_t 6 s18_D6 s18_G7x0 = true := rfl
noncomputable def s18_G7x1 : List StP := [([w5,w52,w58,w67,w86,w101],[8,278,276,2,273,22,163,265,1,7,30,12,264,35,271,3,4,5,6,274,9,10,11,34,16,277,17,18,19,20,21,76,71,26,27,28,31,36,0]),([w14,w52,w58,w67,w86,w101],[2,278,277,8,273,1,163,266,22,7,31,34,271,17,264,276,3,4,5,6,275,9,10,274,11,12,13,14,15,68,35,19,20,21,23,24,25,149,150,43,29,30,294,32,36,0]),([w52,w58,w67,w83,w86,w101],[1,2,264,3,4,5,6,7,8,274,9,10,11,278,276,273,12,13,14,15,16,277,17,18,19,20,21,163,44,22,23,24,25,26,27,28,105,29,30,31,34,265,35,266,33,0]),([w52,w58,w67,w86,w101,w113],[1,2,271,3,4,5,6,7,8,275,9,10,274,11,34,276,277,68,35,278,273,19,20,21,22,76,71,149,150,43,163,30,294,31,32,33,12,266,17,265,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G7x1_ok : K true s18_T s18_t 6 s18_D6 s18_G7x1 = true := rfl
noncomputable def s18_G7x2 : List StP := [([w52,w58,w67,w86,w101,w110],[1,2,198,3,4,5,6,8,105,275,31,171,79,12,13,14,15,277,17,18,278,273,22,23,24,25,26,27,28,163,29,131,7,255,33,34,35,36,276,16,199,0]),([w52,w58,w64,w67,w86,w101],[1,2,212,3,4,5,6,278,277,51,273,7,8,275,9,10,11,12,13,14,15,16,90,82,163,19,20,21,22,23,24,25,45,46,43,31,199,276,76,17,255,29,211,30,331,131,50,34,0]),([w2,w52,w58,w67,w86,w101],[8,278,275,2,273,166,211,1,163,199,7,212,277,29,276,12,17,198,3,4,5,6,105,31,79,13,14,15,16,90,82,22,23,24,25,45,46,43,32,50,34,0]),([w22,w52,w58,w67,w86,w101],[2,278,277,8,273,1,163,255,22,31,198,12,276,34,16,212,3,4,5,6,7,275,9,10,11,13,14,15,17,18,19,20,21,23,24,25,26,27,28,29,30,171,331,32,33,35,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G7x2_ok : K true s18_T s18_t 6 s18_D6 s18_G7x2 = true := rfl
noncomputable def s18_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s18_G7x0) (BL [])) (BL [])) (BL s18_G7x1)) (BL [])) (BL [])) (BL s18_G7x2))
theorem s18_I7 : LevelNT true s18_T 7 s18_D7 := (LN (LN (LN (LN (LN (LN (LL s18_B s18_W s18_I6 s18_G7x0_ok) levelEmpty) levelEmpty) (LL s18_B s18_W s18_I6 s18_G7x1_ok)) levelEmpty) levelEmpty) (LL s18_B s18_W s18_I6 s18_G7x2_ok))
noncomputable def s18_G8x0 : List StP := [([w52,w58,w67,w86,w101],[1,2,163,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_G8x0_ok : K true s18_T s18_t 7 s18_D7 s18_G8x0 = true := rfl
noncomputable def s18_D8 : BTree StP := (BL s18_G8x0)
theorem s18_I8 : LevelNT true s18_T 8 s18_D8 := (LL s18_B s18_W s18_I7 s18_G8x0_ok)
theorem s18_L : LowN true s18_R s18_T 9 := lowSearchT s18_B s18_I8 0 rfl
def stop_T : Nat := 0x0a335f77aa33ff00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,16,18),(2,41,45),(3,0,8),(4,0,16),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_slice : SliceN true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5]) := mkSlice (w := 4) stop_B s18_B s18_L rfl
theorem stop_L : LowN true stop_R stop_T 10 := lowProjected (k := 9) stop_B stop_slice (by decide)

def target (x : Fin 6 → Bool) : Bool :=
  (17711707941956747519 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xf5cca08855cc00ff
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨8, by decide⟩
    let r2 : Row := ⟨24, by decide⟩
    let r3 : Row := ⟨25, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.and, [0,3]⟩,⟨.or, [4,5]⟩,⟨.not, [6]⟩,⟨.or, [3,7]⟩,⟨.not, [9]⟩,⟨.or, [1,3]⟩,⟨.or, [0,4]⟩,⟨.and, [2,5]⟩,⟨.or, [8,13]⟩,⟨.and, [14,11]⟩,⟨.and, [15,12]⟩,⟨.or, [10,16]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129839__k12

theorem PEqualNP.Outside.V_meta_129839__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17711707941956747519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17711707941956747519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129839__k12.LB.upper, PEqualNP.Outside.V_meta_129839__k12.LB.lower⟩
