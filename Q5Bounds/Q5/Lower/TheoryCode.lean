import Q5Bounds.Q5.Lower.RecoverUnannotated
import Q5Bounds.Q5.Lower.Two.Theory

/-! # Exact recognition of theory axioms on Hilbert lines

The two copies of the relation in Collection differ by a shift across the
binder for the collecting set. Compare both occurrences in one traversal.
The depth counts binders inside the relation. A parameter moves by one
in Collection and stays put in Separation. Neither predicate may read
the set being formed. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang separation collection pureSentence choice)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair num)

open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.close
  LaverWA0.WholenessProof.slot LaverWA0.WholenessProof.ctx LaverWA0.WholenessProof.params
  LaverWA0.WholenessProof.top LaverWA0.WholenessProof.wk LaverWA0.WholenessProof.mem
  from Q5Bounds.Theory.WholenessProof
open WholenessProof (onTuple top wk params)

section
variable {α : Type} [Coding α]

def memAt (i j : α) : α := pair (num 2) (pair (bvar i) (pair (bvar j) (num 0)))
def eqAt (i j : α) : α := op 3 (bvar i) (bvar j)
def allAt (p : α) : α := pair (num 9) p
def someAt (p : α) : α := pair (num 10) p
def sepAt (p : α) : α := allAt (someAt (allAt
  (op 8 (memAt (num 0) (num 1)) (op 5 (memAt (num 0) (num 2)) p))))
def collAt (p q : α) : α := allAt (op 7
  (allAt (op 7 (memAt (num 0) (num 1)) (someAt p)))
  (someAt (allAt (op 7 (memAt (num 0) (num 2))
    (someAt (op 5 (memAt (num 0) (num 2)) q))))))
end

/-- k is 0 for Separation and 1 for Collection. -/
def Slot (n k d i j : Nat) : Prop :=
  (i < d + k + 1 ∧ j = i) ∨ (d + 3 ≤ i ∧ i < d + 3 + n ∧ j = i+k)

inductive Body (n k : Nat) : Nat → Nat → Nat → Prop where
  | bot {d} : Body n k d 0 0
  | eq {d i j u v} : Slot n k d i j → Slot n k d u v →
      Body n k d (eqAt i u) (eqAt j v)
  | mem {d i j u v} : Slot n k d i j → Slot n k d u v →
      Body n k d (memAt i u) (memAt j v)
  | imp {d p q r s} : Body n k d p q → Body n k d r s →
      Body n k d (op 7 p r) (op 7 q s)
  | all {d p q} : Body n k (d+1) p q → Body n k d (allAt p) (allAt q)

private abbrev Env (m : Nat) (B : SortContext lang) := Fin m → Term lang B [] ()
variable {n k d m : Nat} {B C : SortContext lang}

private structure Layout (n k d : Nat) (a : Env m B) (b : Env m C) : Prop where
  bound : ∀ x, ∃ i j, a x = .bvar i ∧ b x = .bvar j
  slots : ∀ i j, Slot n k d i j ↔ ∃ x, term (a x) = bvar i ∧ term (b x) = bvar j

private abbrev up (a : Env m B) : Env (m+1) (()::B) := Fin.cases LaverWA0.WholenessProof.top (LaverWA0.WholenessProof.wk ∘ a)

private theorem Layout.upward {a : Env m B} {b : Env m C} (l : Layout n k d a b) :
    Layout n k (d+1) (up a) (up b) where
  bound x := by
    refine Fin.cases ?_ (fun i => ?_) x
    · exact ⟨.here,.here,rfl,rfl⟩
    obtain ⟨p,q,hp,hq⟩ := l.bound i
    exact ⟨.there p,.there q,congrArg LaverWA0.WholenessProof.wk hp,congrArg LaverWA0.WholenessProof.wk hq⟩
  slots i j := by
    constructor
    · intro h
      rcases i with _ | i
      · have : j = 0 := by unfold Slot at h; omega
        exact ⟨0,rfl,by rw [this];rfl⟩
      rcases j with _ | j
      · unfold Slot at h; omega
      obtain ⟨x,hx,hy⟩ := (l.slots i j).mp (by unfold Slot at *; omega)
      obtain ⟨p,q,hp,hq⟩ := l.bound x
      rw [hp,term] at hx
      rw [hq,term] at hy
      have e : p.index = i := (join_eq.mp hx).2
      have f : q.index = j := (join_eq.mp hy).2
      subst i j
      refine ⟨x.succ,?_,?_⟩
      · change term (LaverWA0.WholenessProof.wk (a x)) = _
        rw [hp]; rfl
      · change term (LaverWA0.WholenessProof.wk (b x)) = _
        rw [hq]; rfl
    · rintro ⟨x,hx,hy⟩
      induction x using Fin.cases with
      | zero =>
        have hi : 0 = i := (join_eq.mp hx).2
        have hj : 0 = j := (join_eq.mp hy).2
        unfold Slot; omega
      | succ x =>
        obtain ⟨p,q,hp,hq⟩ := l.bound x
        have h := (l.slots p.index q.index).mpr ⟨x,by rw [hp];rfl,by rw [hq];rfl⟩
        change term (LaverWA0.WholenessProof.wk (a x)) = _ at hx
        change term (LaverWA0.WholenessProof.wk (b x)) = _ at hy
        rw [hp] at hx
        rw [hq] at hy
        have hi : p.index + 1 = i := (join_eq.mp hx).2
        have hj : q.index + 1 = j := (join_eq.mp hy).2
        unfold Slot at *; omega

private theorem body_iff {a : Env m B} {b : Env m C} (l : Layout n k d a b) (p q : Nat) :
    Body n k d p q ↔ ∃ φ : HF.Formula m, formula (onTuple φ a) = p ∧ formula (onTuple φ b) = q := by
  constructor
  · intro h
    induction h generalizing m B C with
    | bot => exact ⟨.bot,rfl,rfl⟩
    | eq h g | mem h g =>
      obtain ⟨x,hx,hx'⟩ := (l.slots ..).mp h
      obtain ⟨y,hy,hy'⟩ := (l.slots ..).mp g
      first | refine ⟨.eq x y,?_,?_⟩ <;> simp only [onTuple,formula,hx,hy,hx',hy'] <;> rfl
            | refine ⟨.mem x y,?_,?_⟩ <;>
                simp only [onTuple,LaverWA0.WholenessProof.mem,formula,args,hx,hy,hx',hy'] <;> rfl
    | imp _ _ left right =>
      obtain ⟨s,hs,gs⟩ := left l
      obtain ⟨t,ht,gt⟩ := right l
      exact ⟨.imp s t,congrArg (join 7) (congrArg₂ join hs ht),
        congrArg (join 7) (congrArg₂ join gs gt)⟩
    | all _ ih =>
      obtain ⟨s,hs,gs⟩ := ih l.upward
      exact ⟨.all s,congrArg (join 9) hs,congrArg (join 9) gs⟩
  · rintro ⟨φ,rfl,rfl⟩
    induction φ generalizing B C d with
    | bot => exact .bot
    | eq i j | mem i j =>
      obtain ⟨u,v,hu,hv⟩ := l.bound i
      obtain ⟨s,t,hs,ht⟩ := l.bound j
      have x := (l.slots u.index v.index).mpr ⟨i,by rw [hu];rfl,by rw [hv];rfl⟩
      have y := (l.slots s.index t.index).mpr ⟨j,by rw [hs];rfl,by rw [ht];rfl⟩
      simp only [onTuple,hu,hv,hs,ht]
      first | exact .eq x y | exact .mem x y
    | imp _ _ left right => exact .imp (left l) (right l)
    | all _ ih => exact .all (ih l.upward)

local notation "wkₛ" => LaverWA0.WholenessProof.wk
local notation "topₛ" => LaverWA0.WholenessProof.top
local notation "ctxₛ" => LaverWA0.WholenessProof.ctx
local notation "slotₛ" => LaverWA0.WholenessProof.slot
local notation "paramₛ" => LaverWA0.WholenessProof.params

private theorem index (x : Fin n) : (slotₛ n x).index = x.val := by
  induction n with
  | zero => exact x.elim0
  | succ n ih =>
    induction x using Fin.cases with
    | zero => rfl
    | succ x => exact congrArg Nat.succ (ih x)

private abbrev sepEnv (n : Nat) : Env (n+1) (()::()::()::ctxₛ n) :=
  Fin.cases topₛ (wkₛ ∘ wkₛ ∘ wkₛ ∘ paramₛ n)
private abbrev colLeft (n : Nat) : Env (n+2) (()::()::()::ctxₛ n) :=
  Fin.cases topₛ (Fin.cases (wkₛ topₛ) (wkₛ ∘ wkₛ ∘ wkₛ ∘ paramₛ n))
private abbrev colRight (n : Nat) : Env (n+2) (()::()::()::()::ctxₛ n) :=
  Fin.cases topₛ (Fin.cases (wkₛ topₛ) (wkₛ ∘ wkₛ ∘ wkₛ ∘ wkₛ ∘ paramₛ n))

private theorem bv_inj {x y : Nat} (e : bvar x = bvar y) : x = y :=
  (join_eq (a := 0) (c := 0) (b := x) (d := y) |>.mp e).2

private theorem sepLayout (n : Nat) : Layout n 0 0 (sepEnv n) (sepEnv n) where
  bound x := by
    induction x using Fin.cases with
    | zero => exact ⟨.here,.here,rfl,rfl⟩
    | succ i =>
      exact ⟨.there (.there (.there (slotₛ n i))),.there (.there (.there (slotₛ n i))),rfl,rfl⟩
  slots i j := by
    unfold Slot
    have e (v : Fin n) : term (sepEnv n v.succ) = bvar (v.val+3) :=
      by rw [← index v]; rfl
    constructor
    · rintro (⟨h,ej⟩ | ⟨h,f,ej⟩) <;> subst j
      · have : i = 0 := by omega
        subst i
        exact ⟨0,rfl,rfl⟩
      · let v : Fin n := ⟨i-3,by omega⟩
        have ev := (e v).trans (congrArg bvar (show v.val+3 = i by dsimp [v];omega))
        exact ⟨v.succ,ev,ev⟩
    · rintro ⟨x,hx,hy⟩
      induction x using Fin.cases with
      | zero =>
        have : 0 = i := (join_eq.mp hx).2
        have : 0 = j := (join_eq.mp hy).2
        omega
      | succ x =>
        rw [e] at hx hy
        have : x.val+3 = i := bv_inj hx
        have : x.val+3 = j := bv_inj hy
        omega

private theorem colLayout (n : Nat) : Layout n 1 0 (colLeft n) (colRight n) where
  bound x := by
    induction x using Fin.cases with
    | zero => exact ⟨.here,.here,rfl,rfl⟩
    | succ i =>
      induction i using Fin.cases with
      | zero => exact ⟨.there .here,.there .here,rfl,rfl⟩
      | succ x =>
        exact ⟨.there (.there (.there (slotₛ n x))),
          .there (.there (.there (.there (slotₛ n x)))),rfl,rfl⟩
  slots i j := by
    unfold Slot
    have e (v : Fin n) : term (colLeft n v.succ.succ) = bvar (v.val+3) :=
      by rw [← index v]; rfl
    have f (v : Fin n) : term (colRight n v.succ.succ) = bvar (v.val+4) :=
      by rw [← index v]; rfl
    constructor
    · rintro (⟨h,ej⟩ | ⟨h,g,ej⟩) <;> subst j
      · have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · exact ⟨0,rfl,rfl⟩
        · exact ⟨1,rfl,rfl⟩
      · let v : Fin n := ⟨i-3,by omega⟩
        refine ⟨v.succ.succ,(e v).trans (congrArg bvar ?_),(f v).trans (congrArg bvar ?_)⟩ <;>
          dsimp [v] <;> omega
    · rintro ⟨x,hx,hy⟩
      induction x using Fin.cases with
      | zero =>
        have : 0 = i := (join_eq.mp hx).2
        have : 0 = j := (join_eq.mp hy).2
        omega
      | succ x =>
        induction x using Fin.cases with
        | zero =>
          have : 1 = i := (join_eq.mp hx).2
          have : 1 = j := (join_eq.mp hy).2
          omega
        | succ x =>
          rw [e] at hx
          rw [f] at hy
          have : x.val+3 = i := bv_inj hx
          have : x.val+4 = j := bv_inj hy
          omega

def wrap : Nat → Nat → Nat
  | 0, p => p
  | n+1, p => wrap n (allAt p)

private theorem code_close (n : Nat) (p : Formula lang (ctxₛ n) []) :
    formula (LaverWA0.WholenessProof.close n p) = wrap n (formula p) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (.forallE () p)

/-- The flag at n records a schema after removing n parameter binders. -/
inductive Schema : Nat → Nat → Prop where
  | sep {n p} : Body n 0 0 p p → Schema n (sepAt p)
  | coll {n p q} : Body n 1 0 p q → Schema n (collAt p q)
  | close {n p} : Schema (n+1) p → Schema n (allAt p)

private theorem lower {p : Nat} (a : Schema n p) : Schema 0 (wrap n p) := by
  induction n generalizing p with
  | zero => exact a
  | succ n ih => exact ih (.close a)

def FixedAxiom (p : Nat) : Prop :=
  (∃ ax, p = formula (pureSentence (PureZFCore.sentence ax))) ∨
  p = formula choice ∨ p = formula superTwoSentence

def Accepted (p : Nat) := FixedAxiom p ∨ Schema 0 p

private theorem jp (x y : Nat) : pair x y = join x y := rfl
private theorem nm (x : Nat) : num x = x := rfl

private theorem sep_form (φ : HF.Formula (n+1)) :
    formula (separation φ) = wrap n (sepAt (formula (onTuple φ (sepEnv n)))) := by
  unfold separation
  rw [code_close]
  simp only [formula,LaverWA0.WholenessProof.mem,args,sepAt,allAt,someAt,op,memAt,bvar,jp,nm]
  rfl

private theorem col_form (φ : HF.Formula (n+2)) :
    formula (collection φ) = wrap n
      (collAt (formula (onTuple φ (colLeft n))) (formula (onTuple φ (colRight n)))) := by
  unfold collection
  rw [code_close]
  simp only [formula,LaverWA0.WholenessProof.mem,args,collAt,allAt,someAt,op,memAt,bvar,jp,nm]
  rfl

private theorem generates {p : Nat} (s : Schema n p) :
    ∃ a, PureZF a ∧ formula a = wrap n p := by
  induction s with
  | @sep n p b =>
    obtain ⟨φ,h,_⟩ := (body_iff (sepLayout n) _ _).mp b
    refine ⟨_,.sep φ,?_⟩
    rw [sep_form,h]
  | @coll n p q b =>
    obtain ⟨φ,h,g⟩ := (body_iff (colLayout n) _ _).mp b
    refine ⟨_,.collect φ,?_⟩
    rw [col_form,h,g]
  | close _ ih => exact ih

theorem accepted_iff (p : Nat) : Accepted p ↔ ∃ s, ZFCsuperTwo s ∧ formula s = p := by
  constructor
  · rintro ((⟨ax,e⟩|e|e)|s)
    · exact ⟨_,.inl (.inl (.core ax)),e.symm⟩
    · exact ⟨choice,.inl (.inr rfl),e.symm⟩
    · exact ⟨superTwoSentence,.inr rfl,e.symm⟩
    · obtain ⟨a,h,e⟩ := generates s
      exact ⟨_,.inl (.inl h),e⟩
  · rintro ⟨s,hs,rfl⟩
    rcases hs with (zf|rfl)|rfl
    · cases zf with
      | core ax => exact .inl (.inl ⟨ax,rfl⟩)
      | sep φ =>
        rw [sep_form]
        exact .inr (lower (.sep ((body_iff (sepLayout _) _ _).mpr ⟨φ,rfl,rfl⟩)))
      | collect φ =>
        rw [col_form]
        exact .inr (lower (.coll ((body_iff (colLayout _) _ _).mpr ⟨φ,rfl,rfl⟩)))
    · exact .inl (.inr (.inl rfl))
    · exact .inl (.inr (.inr rfl))

private theorem free_ctx {F G : SortContext lang} (p : Formula lang B G)
    (σ : VariableRenaming G F) (same : ∀ {s} (i : Variable G s), (σ i).index = i.index) :
    formula (p.renameMapped VariableRenaming.id σ) =
      formula p := by
  have terms {B : SortContext lang} {s : lang.SortSymbol} (t : Term lang B G s) :
      term (t.renameMapped VariableRenaming.id σ) =
        term t := by
    induction t using Term.rec (motive_2 := fun _ (ts : Arguments lang B G _) =>
      args (ts.renameMapped VariableRenaming.id σ) =
        args ts) with
    | bvar => rfl
    | fvar i => exact congrArg (join 1) (same i)
    | app _ _ ih => exact congrArg (join 2) ih
    | nil => rfl
    | cons _ _ ih jh => exact congrArg₂ join ih jh
  have lists {B I : SortContext lang} (ts : Arguments lang B G I) :
      args (ts.renameMapped VariableRenaming.id σ) = args ts := by
    induction ts using Arguments.rec
      (motive_1 := fun s (t : Term lang B G s) =>
        term (t.renameMapped VariableRenaming.id σ) = term t) with
    | bvar => rfl
    | fvar i => exact congrArg (join 1) (same i)
    | app _ _ ih => exact congrArg (join 2) ih
    | nil => rfl
    | cons _ _ ih jh => exact congrArg₂ join ih jh
  induction p with
  | truth | falsum => rfl
  | rel _ ts => exact congrArg (join 2) (lists ts)
  | equal a b => exact congrArg (join 3) (congrArg₂ join (terms a) (terms b))
  | neg _ ih | forallE _ _ ih | existsE _ _ ih =>
    simp only [Formula.renameMapped,VariableRenaming.lift_id,formula,ih σ same terms lists]
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    simp only [Formula.renameMapped,formula,ih σ same terms lists,jh σ same terms lists]

variable {F : SortContext lang}

theorem fromSentence (s : Sentence lang) :
    formula (Formula.fromSentence (free := F) s) = formula s := by
  cases F with
  | nil => rfl
  | cons i F => exact free_ctx s VariableRenaming.empty (fun i => nomatch i)

theorem line_iff (p : OpenFormula lang F) :
    Accepted (formula p) ↔ ∃ s, ZFCsuperTwo s ∧ Formula.fromSentence s = p := by
  rw [accepted_iff]
  exact exists_congr fun s => and_congr_right fun _ => by rw [← LineCode.formula_eq,fromSentence]

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
