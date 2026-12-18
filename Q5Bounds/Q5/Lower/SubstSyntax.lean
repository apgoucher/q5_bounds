import Q5Bounds.Q5.Lower.ProofCode

/-!
# Checking substitution on numerical codes

The test compares a pair of expression codes. The first `d` bound variables
are local to the expression being traversed. The next slot is replaced by
a supplied open term. Zero in that field switches off the substitution and
gives a syntax test, since no well-scoped open term has code zero.
-/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open LineCode (formula term args)
open VariableSubstitution (liftBound weakenBound boundId freeId)

namespace Inst

/-- At depth d, the free variable i maps to code y. -/
abbrev Action := Nat → Nat → Nat → Prop
def keep : Action := fun _ i y => y = join 1 i

namespace Cert

/-- Each record stores the judgment and the two child certificates.
Unused children have code zero. -/
def node (r f t d x y l u : Nat) : Nat :=
  join (join r (join f (join t d))) (join (join x y) (join l u))

inductive MappedTerms (I : Action) (f t d : Nat) : Nat → Nat → Nat → Prop
  | bound {i} (lt : i < d) :
      MappedTerms I f t d (join 0 i) (join 0 i) (node 0 f t d (join 0 i) (join 0 i) 0 0)
  | insert (nz : t ≠ 0) :
      MappedTerms I f t d (join 0 d) t (node 0 f t d (join 0 d) t 0 0)
  | free {i y} (lt : i < f) (m : I d i y) :
      MappedTerms I f t d (join 1 i) y (node 0 f t d (join 1 i) y 0 0)
  | app {x y l} (h : MappedTerms I f t d x y l) :
      MappedTerms I f t d (join 2 (join x 0)) (join 2 (join y 0))
        (node 0 f t d (join 2 (join x 0)) (join 2 (join y 0)) l 0)

inductive MappedForms (I : Action) (f t : Nat) : Nat → Nat → Nat → Nat → Prop
  | bot {d} : MappedForms I f t d (join 0 0) (join 0 0) (node 1 f t d (join 0 0) (join 0 0) 0 0)
  | top {d} : MappedForms I f t d (join 1 0) (join 1 0) (node 1 f t d (join 1 0) (join 1 0) 0 0)
  | rel {d a b x y l u} (left : MappedTerms I f t d a x l) (right : MappedTerms I f t d b y u) :
      MappedForms I f t d (join 2 (join a (join b 0))) (join 2 (join x (join y 0)))
        (node 1 f t d (join 2 (join a (join b 0))) (join 2 (join x (join y 0))) l u)
  | eq {d a b x y l u} (left : MappedTerms I f t d a x l) (right : MappedTerms I f t d b y u) :
      MappedForms I f t d (join 3 (join a b)) (join 3 (join x y))
        (node 1 f t d (join 3 (join a b)) (join 3 (join x y)) l u)
  | neg {d a x l} (h : MappedForms I f t d a x l) :
      MappedForms I f t d (join 4 a) (join 4 x) (node 1 f t d (join 4 a) (join 4 x) l 0)
  | bin {d a b x y k l u} (lo : 5 ≤ k) (hi : k ≤ 8)
      (left : MappedForms I f t d a x l) (right : MappedForms I f t d b y u) :
      MappedForms I f t d (join k (join a b)) (join k (join x y))
        (node 1 f t d (join k (join a b)) (join k (join x y)) l u)
  | quant {d a x k l} (lo : 9 ≤ k) (hi : k ≤ 10) (h : MappedForms I f t (d+1) a x l) :
      MappedForms I f t d (join k a) (join k x) (node 1 f t d (join k a) (join k x) l 0)

abbrev Terms := MappedTerms keep
abbrev Forms := MappedForms keep

end Cert

/-- The finite table checks only the judgment. Its derivation carries
a certificate that can also be checked one node at a time. -/
def Terms (f t d x y : Nat) : Prop := ∃ c, Cert.Terms f t d x y c
def Forms (f t d x y : Nat) : Prop := ∃ c, Cert.Forms f t d x y c

variable {B C F G : SortContext lang} {s : lang.SortSymbol} {t d x y : Nat}

private theorem index_lt (i : Variable F s) : i.index < F.length := by
  induction i with
  | here => exact Nat.succ_pos _
  | there _ ih => exact Nat.succ_lt_succ ih

private theorem index_get {i : Nat} (lt : i < F.length) :
    ∃ j : Variable F (), j.index = i := by
  induction F generalizing i with
  | nil => simp at lt
  | cons s F ih =>
    cases i with
    | zero => exact ⟨.here,rfl⟩
    | succ i =>
      obtain ⟨j,e⟩ := ih (Nat.lt_of_succ_lt_succ lt)
      exact ⟨.there j,congrArg Nat.succ e⟩

private inductive Rigid : Term lang B F () → Prop
  | free (i : Variable F ()) : Rigid (.fvar i)
  | app {a} (h : Rigid a) : Rigid (.app () (.cons a .nil))

private theorem rigid (a : OpenTerm lang F ()) : Rigid a := by
  match a with
  | .bvar i => nomatch i
  | .fvar i => exact .free i
  | .app () (.cons x .nil) => exact .app (rigid x)

termination_by termSize a
decreasing_by simp [termSize,argsSize]

private theorem Rigid.up {a : Term lang B F ()} (h : Rigid a) (s : lang.SortSymbol) :
    Rigid (a.weakenBound s) ∧ term (a.weakenBound s) = term a := by
  induction h with
  | free => exact ⟨.free _,rfl⟩
  | app _ ih => exact ⟨.app ih.1,congrArg (fun n => join 2 (join n 0)) ih.2⟩

private theorem nonzero (a : OpenTerm lang F ()) : term a ≠ 0 := by
  match a with
  | .bvar i => nomatch i
  | .fvar i => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.left_le_pair _ _))
  | .app f ts => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.left_le_pair _ _))

/-- A substitution remains compatible under every new binder. A free
variable has a rigid image or refers to the binder at depth d. -/
private structure Fits (I : Action) (t d : Nat) (β : VariableSubstitution lang B C G)
    (σ : VariableSubstitution lang F C G) : Prop where
  unique : ∀ {e i x y}, I e i x → I e i y → x = y
  old : ∀ i, i < d → ∃ j : Variable B (), j.index = i
  slot : t ≠ 0 → ∃ j : Variable B (), j.index = d
  act : ∀ (i : Variable B ()),
    (i.index < d ∧ ∃ j, β i = .bvar j ∧ j.index = i.index) ∨
    (i.index = d ∧ t ≠ 0 ∧ Rigid (β i) ∧ term (β i) = t)
  free : ∀ i : Variable F (),
    (Rigid (σ i) ∧ ∀ e, I e i.index (term (σ i))) ∨
    ∃ j, σ i = .bvar j ∧ j.index = d ∧ ∀ e, I e i.index (join 0 e)

namespace Fits
variable {I : Action} {β : VariableSubstitution lang B C G} {σ : VariableSubstitution lang F C G}

private theorem up (h : Fits I t d β σ) (s : lang.SortSymbol) :
    Fits I t (d+1) (liftBound s β) (weakenBound s σ) where
  unique := h.unique
  old i lt := by
    cases i with
    | zero => exact ⟨.here,rfl⟩
    | succ i =>
      obtain ⟨j,e⟩ := h.old i (Nat.lt_of_succ_lt_succ lt)
      exact ⟨.there j,congrArg Nat.succ e⟩
  slot nz := by
    obtain ⟨j,e⟩ := h.slot nz
    exact ⟨.there j,congrArg Nat.succ e⟩
  act i := by
    cases i with
    | here => exact .inl ⟨Nat.succ_pos _,.here,rfl,rfl⟩
    | there i =>
      rcases h.act i with ⟨lt,j,e,idx⟩|⟨idx,nz,r,e⟩
      · left
        refine ⟨Nat.succ_lt_succ lt,.there j,?_,congrArg Nat.succ idx⟩
        change (β i).weakenBound s = _
        rw [e]
        rfl
      · exact .inr ⟨congrArg Nat.succ idx,nz,(r.up s).1,(r.up s).2.trans e⟩
  free i := by
    rcases h.free i with ⟨r,m⟩|⟨j,e,idx,m⟩
    · exact .inl ⟨(r.up s).1,fun k => (r.up s).2.symm ▸ m k⟩
    · exact .inr ⟨.there j,congrArg (Term.weakenBound (σ := lang) s) e,congrArg Nat.succ idx,m⟩

private theorem image (h : Fits I t d β σ) (i : Variable F ()) : I d i.index (term (σ i)) := by
  rcases h.free i with ⟨_,m⟩|⟨j,e,idx,m⟩
  · exact m d
  · rw [e,term,idx]
    exact m d

private theorem root (a : OpenTerm lang F ()) :
    Fits keep (term a) 0 (VariableSubstitution.instantiateTop a) freeId where
  unique p q := Eq.trans p (Eq.symm q)
  old _ lt := by omega
  slot _ := ⟨.here,rfl⟩
  act i := by
    cases i with
    | here => exact .inr ⟨rfl,nonzero a,rigid a,rfl⟩
    | there i => nomatch i
  free i := .inl ⟨.free i,fun _ => rfl⟩

private theorem empty : Fits keep 0 0 (boundId (σ := lang) (bound := []) (free := F)) freeId where
  unique p q := Eq.trans p (Eq.symm q)
  old _ lt := by omega
  slot nz := (nz rfl).elim
  act i := nomatch i
  free i := .inl ⟨.free i,fun _ => rfl⟩

private theorem terms (h : Fits I t d β σ) (a : Term lang B F ()) :
    ∃ c, Cert.MappedTerms I F.length t d (term a) (term (a.substituteMapped β σ)) c := by
  match a with
  | .bvar i =>
    rw [Term.substituteMapped,term]
    rcases h.act i with ⟨lt,j,e,idx⟩|⟨idx,nz,r,e⟩
    · rw [e,term,idx]; exact ⟨_,.bound lt⟩
    · rw [idx,e]; exact ⟨_,.insert nz⟩
  | .fvar i => exact ⟨_,.free (index_lt i) (h.image i)⟩
  | .app () (.cons x .nil) =>
    obtain ⟨_,m⟩ := terms h x
    exact ⟨_,.app m⟩
termination_by termSize a
decreasing_by simp [termSize,argsSize]

private theorem readTerm (h : Fits I t d β σ) {c}
    (m : Cert.MappedTerms I F.length t d x y c) :
    ∃ a : Term lang B F (), term a = x ∧ term (a.substituteMapped β σ) = y := by
  induction m with
  | bound lt =>
    obtain ⟨i,rfl⟩ := h.old _ lt
    rcases h.act i with ⟨_,j,e,idx⟩|⟨idx,_⟩
    · refine ⟨.bvar i,rfl,?_⟩
      rw [Term.substituteMapped,e,term,idx]
    · omega
  | insert nz =>
    obtain ⟨i,ei⟩ := h.slot nz
    rcases h.act i with ⟨lt,_⟩|⟨_,_,_,e⟩
    · omega
    · exact ⟨.bvar i,congrArg (join 0) ei,e⟩
  | free lt m =>
    obtain ⟨i,rfl⟩ := index_get lt
    exact ⟨.fvar i,rfl,h.unique (h.image i) m⟩
  | app _ ih =>
    obtain ⟨a,rfl,rfl⟩ := ih
    exact ⟨.app () (.cons a .nil),rfl,rfl⟩

private theorem forms (h : Fits I t d β σ) (p : Formula lang B F) :
    ∃ c, Cert.MappedForms I F.length t d (formula p) (formula (p.substituteMapped β σ)) c := by
  induction p generalizing d C with
  | falsum => exact ⟨_,.bot⟩
  | truth => exact ⟨_,.top⟩
  | rel r ts =>
    match r,ts with
    | (), .cons x (.cons y .nil) =>
      obtain ⟨_,l⟩ := h.terms x
      obtain ⟨_,r⟩ := h.terms y
      exact ⟨_,.rel l r⟩
  | equal x y =>
    obtain ⟨_,l⟩ := h.terms x
    obtain ⟨_,r⟩ := h.terms y
    exact ⟨_,.eq l r⟩
  | neg _ ih =>
    obtain ⟨_,m⟩ := ih h
    exact ⟨_,.neg m⟩
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    rw [formula,Formula.substituteMapped,formula]
    obtain ⟨_,l⟩ := ih h
    obtain ⟨_,r⟩ := jh h
    exact ⟨_,.bin (by decide) (by decide) l r⟩
  | forallE s _ ih | existsE s _ ih =>
    rw [formula,Formula.substituteMapped,formula]
    obtain ⟨_,m⟩ := ih (h.up s)
    exact ⟨_,.quant (by decide) (by decide) m⟩

private theorem readForm (h : Fits I t d β σ) {c}
    (m : Cert.MappedForms I F.length t d x y c) :
    ∃ p : Formula lang B F, formula p = x ∧ formula (p.substituteMapped β σ) = y := by
  induction m generalizing B C with
  | bot => exact ⟨.falsum,rfl,rfl⟩
  | top => exact ⟨.truth,rfl,rfl⟩
  | rel l r =>
    obtain ⟨a,rfl,rfl⟩ := h.readTerm l
    obtain ⟨b,rfl,rfl⟩ := h.readTerm r
    exact ⟨.rel () (.cons a (.cons b .nil)),rfl,rfl⟩
  | eq l r =>
    obtain ⟨a,rfl,rfl⟩ := h.readTerm l
    obtain ⟨b,rfl,rfl⟩ := h.readTerm r
    exact ⟨.equal a b,rfl,rfl⟩
  | neg _ ih =>
    obtain ⟨a,rfl,rfl⟩ := ih h
    exact ⟨.neg a,rfl,rfl⟩
  | @bin _ _ _ _ _ k _ _ lo hi _ _ ih jh =>
    obtain ⟨a,rfl,rfl⟩ := ih h
    obtain ⟨b,rfl,rfl⟩ := jh h
    rcases (show k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨.conj a b,rfl,rfl⟩
    · exact ⟨.disj a b,rfl,rfl⟩
    · exact ⟨.imp a b,rfl,rfl⟩
    · exact ⟨.iff a b,rfl,rfl⟩
  | @quant _ _ _ k _ lo hi _ ih =>
    obtain ⟨a,rfl,rfl⟩ := ih (h.up ())
    rcases (show k=9 ∨ k=10 by omega) with rfl|rfl
    · exact ⟨.forallE () a,rfl,rfl⟩
    · exact ⟨.existsE () a,rfl,rfl⟩

end Fits

theorem term_iff : Terms F.length 0 0 x x ↔ ∃ a : OpenTerm lang F (), term a = x := by
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨a,e,_⟩ := Fits.empty.readTerm m
    exact ⟨a,e⟩
  · rintro ⟨a,rfl⟩
    simpa only [Terms,Term.substituteMapped_id] using Fits.empty.terms a

theorem formula_iff : Forms F.length 0 0 x x ↔ ∃ a : OpenFormula lang F, formula a = x := by
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨a,e,_⟩ := Fits.empty.readForm m
    exact ⟨a,e⟩
  · rintro ⟨a,rfl⟩
    simpa only [Forms,Formula.substituteMapped_id] using Fits.empty.forms a

/-- All side conditions on the three axiom schemata with annotations.
The search over predicate templates in the equality schema is eliminated
by reading the same template code `u` in both comparisons. -/
def Check (f p k u : Nat) : Prop :=
  (k = 20 → Terms f 0 0 u u ∧ ∃ x y, p = join 7 (join (join 9 x) y) ∧ Forms f u 0 x y) ∧
  (k = 23 → Terms f 0 0 u u ∧ ∃ x y, p = join 7 (join y (join 10 x)) ∧ Forms f u 0 x y) ∧
  (k = 25 → ∃ a b x y, p = join 7 (join (join 3 (join a b)) (join 7 (join x y))) ∧
    Terms f 0 0 a a ∧ Terms f 0 0 b b ∧ Forms f a 0 u x ∧ Forms f b 0 u y)

variable {a : OpenFormula lang F} {k u : Nat}

theorem checked (ax : HilbertBaseAxiom lang a) :
    Check F.length (formula a) (ProofCode.tag ax) (ProofCode.annotation ax) := by
  cases ax <;> simp [Check,ProofCode.tag,ProofCode.annotation]
  · rename_i s p t
    exact ⟨term_iff.mpr ⟨t,rfl⟩,_,_,rfl,(Fits.root t).forms p⟩
  · rename_i s p t
    exact ⟨term_iff.mpr ⟨t,rfl⟩,_,_,rfl,(Fits.root t).forms p⟩
  · rename_i s t u p
    exact ⟨_,_,_,_,rfl,term_iff.mpr ⟨t,rfl⟩,term_iff.mpr ⟨u,rfl⟩,
      (Fits.root t).forms p,(Fits.root u).forms p⟩

end Inst
end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
