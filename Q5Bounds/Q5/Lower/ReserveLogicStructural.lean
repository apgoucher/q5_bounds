import Q5Bounds.Q5.Lower.ReserveLogic
import Q5Bounds.Compiler.Logic

/-!
# Parameter changes and quantifier schemata

The graded rules use the actual three-sorted syntax. A change of free
parameters consumes no additional points. The binder constructions
run at all three sorts, using the argument supplied at invocation.
-/

namespace Q5Bounds.Q5.Lower

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source
open MoveEntryOwner (Tuple)
open MovePullFunding (Base)

local notation "tab" => Q5Bounds.tables

variable {F G : Ctx} {i : Kind} {a : Form F} {m V L : Nat} {code : Op}

private theorem changeFree {b : Form G} (d : Scoped [] [] a m V L code)
    (pull : ∀ m (x : Tuple m G) {V : Nat} (s : Base m V), (space m G).live x s →
      ∃ y : Tuple m F, (space m F).live y s ∧
        Conv Q5Bounds.tables (read b (empty m) x) (read a (empty m) y)) :
    Scoped [] [] b m V L code := by
  intro x s E vs keep live money _ frame
  obtain ⟨y,ok,cv⟩ := pull m x s live
  obtain ⟨k,rest,rfl,caller,tail⟩ := frame.uncons
  exact d y s E (k::rest) keep ok money (fun _ _ _ _ h => nomatch h)
    (.cons (keep.convert caller (.kont cv)) tail)

theorem freeSubst (ρ : VariableSubstitution language F [] G)
    (h : ∀ {s} (j : Variable F s), valueTerm (ρ j) = true)
    (d : Scoped [] [] a m V L code) : Scoped [] [] (a.substituteFree ρ) m V L code := by
  apply changeFree d
  intro m x V s live
  let y : Tuple m F := fun j => (arg m (ρ j) (h j)).run x
  refine ⟨y,fun {_} j => (arg m (ρ j) (h j)).live live,?_⟩
  exact read_subst Q5Bounds.tables a (.free_map ρ) ⟨fun _ => rfl,h⟩
    (Env.ext (fun _ => rfl) (fun _ => rfl))

/-- The weakened formula ignores its newest slot. Supply a value live
at every frontier, including when the unused slot has class sort. -/
theorem strengthen (d : Scoped [] [] (a.weakenFree i) m V L code) :
    Scoped [] [] a m V L code := by
  apply changeFree d
  intro m x V s live
  let c : MoveEntryOwner.Value m i :=
    (MoveEntryTerms.constant (MoveEntryOwner.env Q5Bounds.tables m F) i).run x
  refine ⟨cons c x,?_,(read_lift Q5Bounds.tables a (empty m) x c).symm⟩
  intro _ j
  cases j with
  | here =>
    cases i with
    | num => trivial
    | raw => exact fun _ h => nomatch h
    | cls => exact fun j => nomatch j
  | there k => exact live k

theorem inScope {K : Book F} {Γ : Assumptions F} (d : Scoped [] [] a m V L code) :
    Scoped K Γ a m V L (.shuffle [0] (Γ.length+1) code) := by
  intro x s E vs keep live money _ frame
  obtain ⟨v,tail,rfl,caller,others⟩ := frame.uncons
  have size : Γ.length = tail.length := by simpa [types,stack] using others.length
  refine Checked.shuffle (ys := [v]) rfl ?_
  rw [List.drop_succ_cons,size,List.drop_length]
  exact d x s E [v] keep live money (fun _ _ _ _ h => nomatch h) (.cons caller .nil)

theorem liftSentence {p : Sentence language} (d : Scoped [] [] p m V L code) :
    Scoped [] [] (Formula.fromSentence (free := F) p) m V L code := by
  cases F with
  | nil => exact d
  | cons i G =>
    let r : VariableRenaming ([] : Ctx) (i::G) := VariableRenaming.empty
    change Scoped [] [] (p.renameFree r) m V L code
    have eq : p.renameFree r = p.substituteFree (VariableSubstitution.of_renaming r) :=
      (@Formula.substituteMapped_of_renaming language [] [] (i::G) r p).symm
    rw [eq]
    exact freeSubst (VariableSubstitution.of_renaming r) (fun _ => rfl) d

open private LaverWA0.MoveLive.Source.readTop from Q5Bounds.Compiler.Logic

theorem allSpec (i : Kind) (body : Formula language [i] F) (term : Expr F i)
    (wide : formulaRank (.imp (.forallE i body) (body.instantiateTop term)) ≤ V) :
    Scoped [] [] (.imp (.forallE i body) (body.instantiateTop term)) m V 3
      (lambda 0 (.call 1 [0])) := by
  apply arrowIn (L := 0) wide
  have ht := valueTerm_all term
  intro x s E vs keep live _ _ frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,fn,_⟩ := tail.uncons
  have result := keep.convert caller (.kont (LaverWA0.MoveLive.Source.readTop body term ht x))
  exact Checked.call rfl rfl fn (.spec ((arg m term ht).run x) ((arg m term ht).live live) result)

theorem someIntro (i : Kind) (body : Formula language [i] F) (term : Expr F i)
    (wide : formulaRank (.imp (body.instantiateTop term) (.existsE i body)) ≤ V) :
    Scoped [] [] (.imp (body.instantiateTop term) (.existsE i body)) m V 3
      (lambda 0 (.shuffle [1,0] 2 (.wrap (.call 1 [0])))) := by
  apply arrowIn (L := 0) wide
  have ht := valueTerm_all term
  intro x s E vs keep live _ _ frame
  obtain ⟨k,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨v,_,rfl,value,_⟩ := tail.uncons
  have proof := keep.convert value (LaverWA0.MoveLive.Source.readTop body term ht x)
  refine Checked.shuffle (ys := [v,k]) rfl ?_
  refine Checked.wrap (p := body) (β := empty m) (σ := x) ((arg m term ht).run x)
    ((arg m term ht).live live) proof ?_
  intro G _ old witness
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret witness)

theorem equalSelf (t : Expr F i) :
    Scoped [] [] (.equal t t) m V 0 (.mark (.call 1 [0])) := by
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,caller,_⟩ := frame.uncons
  refine Checked.refl (β := empty m) (σ := x) t ?_
  intro G _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

theorem equalSub (i : Kind) (l r : Expr F i) (p : Formula language [i] F)
    (wide : formulaRank (.imp (.equal l r) ((p.instantiateTop l).imp (p.instantiateTop r))) ≤ V) :
    Scoped [] [] (.imp (.equal l r) ((p.instantiateTop l).imp (p.instantiateTop r))) m V 6
      (lambda 0 (lambda 1 (.shuffle [] 0 (.call 0 [1])))) := by
  have inner : formulaRank ((p.instantiateTop l).imp (p.instantiateTop r)) ≤ V := by
    rw [formulaRank] at wide
    omega
  apply arrowIn (L := 3) wide
  apply arrowIn (L := 0) inner
  have hl := valueTerm_all l
  have hr := valueTerm_all r
  intro x s E vs keep _ _ _ frame
  obtain ⟨_,_,rfl,caller,g⟩ := frame.uncons
  obtain ⟨_,_,rfl,value,h⟩ := g.uncons
  obtain ⟨_,_,rfl,eq,_⟩ := h.uncons
  refine Checked.equate (β := empty m) (σ := x) (j := 2) l r hl hr rfl eq ?_
  intro agree
  have old := LaverWA0.MoveLive.Source.readTop p l hl x
  have next := LaverWA0.MoveLive.Source.readTop p r hr x
  change (arg m l hl).run x = (arg m r hr).run x at agree
  rw [agree] at old
  exact Checked.call rfl rfl caller (.ret (keep.convert (keep.convert value old) next.symm))

private theorem rankLift (p : Form F) (i : Kind) : formulaRank (p.weakenFree i) = formulaRank p := by
  let r : VariableRenaming F (i::F) := fun j => .there j
  change formulaRank (p.renameFree r) = _
  rw [show p.renameFree r = p.substituteFree (VariableSubstitution.of_renaming r) from
    (@Formula.substituteMapped_of_renaming language [] F (i::F) r p).symm]
  exact formulaRank_subst p _

private theorem useNewest {i : language.SortSymbol} {K : Book (i::F)} {Γ : Assumptions (i::F)} {p : Form (i::F)}
    (wide : formulaRank p+3 ≤ V)
    (d : Scoped K Γ ((p.forallFreeTop i).weakenFree i) m V L code) :
    Scoped K Γ p m V (cutCost L 0)
      (.alloc (.call 0 [1]) (List.range (Γ.length+1)) (skip code)) := by
  let given := (p.forallFreeTop i).weakenFree i
  have low : formulaRank given + 1 ≤ V := by
    simp only [given,rankLift,Formula.forallFreeTop,Formula.abstractFreeTop,
      formulaRank,formulaRank_subst]
    omega
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine bind (S := atForm m given) (Γ := (atForm m p).kont :: stack m Γ) low
    (d.weaken _) ?_
  intro x s E vs keep live _ _ frame
  obtain ⟨v,_,rfl,value,tail⟩ := frame.uncons
  obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
  let y := x (s := i) .here
  let σ : Tuple m F := fun j => x (.there j)
  have split : Eq (α := Tuple m (i::F)) (cons y σ) x := by
    funext _ j; cases j <;> rfl
  have same (a : Form (i::F)) : read a (empty m) (cons y σ) = read a (empty m) x :=
    congrArg (fun ts : Tuple m (i::F) => read a (empty m) ts) split
  have start := read_lift tab (p.forallFreeTop i) (empty m) σ y
  have finish := read_abstract tab p (empty m) σ y
  rw [same] at start finish
  have fn := keep.convert value start
  have result := keep.convert caller (.kont finish.symm)
  exact Checked.call rfl rfl fn (.spec y (live .here) result)

theorem allVac (i : Kind) (p : Form F)
    (wide : formulaRank (.imp p ((p.weakenFree i).forallFreeTop i)) ≤ V) :
    Scoped [] [] (.imp p ((p.weakenFree i).forallFreeTop i)) m V 6
      (lambda 0 (.alloc (.shuffle [0] 2 (.call 0 [1])) (List.range 2) (.call 1 [0]))) := by
  apply arrowIn (L := 3) wide
  apply universalIn (L := 0) (a := p.weakenFree i)
  · simp only [formulaRank,Formula.forallFreeTop] at wide
    omega
  exact hypothesis (n := 0) rfl

theorem allDist (i : Kind) (p q : Form (i::F))
    (wide : formulaRank (.imp ((p.imp q).forallFreeTop i)
      (.imp (p.forallFreeTop i) (q.forallFreeTop i))) ≤ V) :
    Scoped [] [] (.imp ((p.imp q).forallFreeTop i)
      (.imp (p.forallFreeTop i) (q.forallFreeTop i))) m V 18
      (lambda 0 (lambda 1 (.alloc (.shuffle [0] 2 (twoCuts 2
        (.alloc (.call 0 [1]) (List.range 3) (skip (.call 0 [2])))
        (.alloc (.call 0 [1]) (List.range 3) (skip (.call 0 [1]))) (.call 1 [0,2])))
        (List.range 3) (.call 1 [0])))) := by
  apply arrowIn (L := 15) wide
  simp only [formulaRank,Formula.forallFreeTop, Formula.abstractFreeTop,formulaRank_subst] at wide
  apply arrowIn (L := 12) (by
    simp only [formulaRank,Formula.forallFreeTop,Formula.abstractFreeTop,formulaRank_subst]
    omega)
  apply universalIn (L := 9) (a := q) (by rw [show formulaRank q.abstractFreeTop = _ from formulaRank_subst q _]; omega)
  apply arrowOut (L := 3) (R := 3) (p := p) (by rw [formulaRank]; omega)
  · apply useNewest (L := 0) (p := p.imp q) (by rw [formulaRank]; omega)
    exact hypothesis (n := 1) rfl
  · apply useNewest (L := 0) (p := p) (by omega)
    exact hypothesis (n := 0) rfl

theorem someElim (i : Kind) (p : Form (i::F)) (q : Form F)
    (wide : formulaRank (.imp ((p.imp (q.weakenFree i)).forallFreeTop i)
      (.imp (p.existsFreeTop i) q)) ≤ V) :
    Scoped [] [] (.imp ((p.imp (q.weakenFree i)).forallFreeTop i)
      (.imp (p.existsFreeTop i) q)) m V 15
      (lambda 0 (lambda 1 (.alloc (.openWitness (.shuffle [1,0] 2 (twoCuts 3
        (.alloc (.call 0 [1]) (List.range 4) (skip (.call 0 [3])))
        (.call 0 [1]) (.call 1 [0,2])))) (List.range 3) (skip (.call 0 [1]))))) := by
  apply arrowIn (L := 12) wide
  simp only [formulaRank,Formula.forallFreeTop,Formula.existsFreeTop,
    Formula.abstractFreeTop,formulaRank_subst,rankLift] at wide
  apply arrowIn (L := 9) (by
    simp only [formulaRank,Formula.existsFreeTop,Formula.abstractFreeTop,formulaRank_subst]
    omega)
  apply witnessOut (L := 0) (R := 6) (a := p) (by
    simp only [Formula.abstractFreeTop,formulaRank_subst]
    omega)
  · exact hypothesis (n := 0) rfl
  apply arrowOut (L := 3) (R := 0) (p := p) (by rw [formulaRank,rankLift]; omega)
  · apply useNewest (L := 0) (p := p.imp (q.weakenFree i)) (by rw [formulaRank,rankLift]; omega)
    exact hypothesis (n := 2) rfl
  · exact hypothesis (n := 0) rfl

end Q5Bounds.Q5.Lower
