import Q5Bounds.Q5.Lower.ReserveLogic
import Q5Bounds.Compiler.Induction

/-! # Literal names and smallness in a finite grid

Numerals use empty support. Their two equality and two membership methods
use no allocations inside the saved body. A smallness mark originating in
the stack is valid throughout the scope of the child command.
-/

namespace Q5Bounds.Q5.Lower.RawAtoms

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source
open MoveEntryOwner (Tuple Value Within rename)
open MoveLiveNest (IsSmallAt)

open private LaverWA0.MoveLive.Source.nu_eq
  LaverWA0.MoveLive.Source.top
  LaverWA0.MoveLive.Source.number
  LaverWA0.MoveLive.Source.oldNumber
  LaverWA0.MoveLive.Source.lessPositive
  LaverWA0.MoveLive.Source.parts
  LaverWA0.MoveLive.Source.membership
  LaverWA0.MoveLive.Source.useLess
  LaverWA0.MoveLive.Source.numeralWithin
  from Q5Bounds.Compiler.Induction

local notation "tab" => Q5Bounds.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {m V L : Nat}
    {code : Op} {q : Form F} {x c : Raw F}

private def equalCode (n : Nat) : Op := lambda n (.shuffle [] 0 (.mark (.call 1 [0])))

private def both (n : Nat) (p q : Op) :=
  twoCuts n p q (.shuffle [1,0] 2 (.join (.call 1 [0])))

def injectiveCode (n : Nat) : Op := both n (equalCode n) (equalCode n)

private theorem equalMap {i j : Kind} (t u : Expr F i) (a b : Expr F j)
    (map : ∀ x : Tuple m F,
      t.eval (dataEnv (empty m) x) = u.eval (dataEnv (empty m) x) →
      a.eval (dataEnv (empty m) x) = b.eval (dataEnv (empty m) x)) (wide : 2 ≤ V) :
    Scoped K Γ (.imp (.equal t u) (.equal a b)) m V 3 (equalCode Γ.length) := by
  unfold equalCode
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine arrowIn (L := 0) wide ?_
  intro x s E vs _ _ _ _ frame
  obtain ⟨_,_,rfl,caller,tail⟩ := frame.uncons
  obtain ⟨_,_,rfl,equation,_⟩ := tail.uncons
  refine Checked.equate (β := empty m) (σ := x) (j := 1) t u (valueTerm_all _) (valueTerm_all _)
    rfl equation ?_
  intro same
  refine Checked.dataEq (β := empty m) (σ := x) a b (valueTerm_all _) (valueTerm_all _) (map x same) ?_
  intro G _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

theorem nuInjective (l n : Expr F .num) (wide : 3 ≤ V) :
    Scoped K Γ (.iff (.equal (nu l) (nu n)) (.equal l n)) m V 9 (injectiveCode Γ.length) := by
  apply iffPair.mpr
  refine pairIn (L := 3) (R := 3) wide ?_ ?_
  · exact equalMap _ _ _ _ (fun x => (LaverWA0.MoveLive.Source.nu_eq x l n).mp) (by omega)
  · exact equalMap _ _ _ _ (fun x => (LaverWA0.MoveLive.Source.nu_eq x l n).mpr) (by omega)

private def forwardCode (n : Nat) := lambda n
  (.shuffle [] 0 (.grant (.mark (.join (.wrap (.call 1 [0]))))))

private def backwardCode (n : Nat) := lambda n
  (.shuffle [1,0] 2 (.openWitness (.fields (.shuffle [] 0
    (.shuffle [1] 2 (.openWitness (.shuffle [] 0 (.literal (.call 2 [0])))))))))

def membersCode (n : Nat) : Op := both n (forwardCode n) (backwardCode n)

private theorem memberRank (u : Raw F) (n : Expr F .num) :
    formulaRank (numeralMembers u n) = 0 := by
  simp only [numeralMembers, numLess, Formula.existsFreeTop, Formula.abstractFreeTop,
    formulaRank, formulaRank_subst, sortRank, Nat.zero_max]

private theorem forward (u : Raw F) (n : Expr F .num) (wide : 2 ≤ V) :
    Scoped K Γ ((member u (nu n)).imp (numeralMembers u n)) m V 3 (forwardCode Γ.length) := by
  have ok := valueTerm_all u
  unfold forwardCode
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine arrowIn (L := 0) (by rw [formulaRank,memberRank]; exact wide) ?_
  intro x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,g⟩ := frame.uncons
  obtain ⟨v,rest,rfl,receipt,_⟩ := g.uncons
  change E s ((atForm m (member u (nu n))).run x) v at receipt
  rw [LaverWA0.MoveLive.Source.membership x u n ok] at receipt
  refine Checked.memberOfNumeral (k := 1) rfl receipt ?_
  intro i hit bound
  let y : Tuple m (.num::F) := cons (.number i) x
  have pos := LaverWA0.MoveLive.Source.lessPositive y LaverWA0.MoveLive.Source.top (n.weakenFree Kind.num) (by
    exact lt_of_lt_of_eq bound (LaverWA0.MoveLive.Source.oldNumber x i n).symm)
  have eq : raw y (u.weakenFree Kind.num) = raw y (nu LaverWA0.MoveLive.Source.top) := by
    rw [raw_lift x (.number i) u,hit]
    exact (nu_eval y LaverWA0.MoveLive.Source.top).symm
  refine Checked.grant pos ?_
  intro G _ old order
  let t : Raw (.num :: F) := u.weakenFree Kind.num
  let b : Raw (.num :: F) := nu LaverWA0.MoveLive.Source.top
  change t.eval (dataEnv (empty m) y) = b.eval (dataEnv (empty m) y) at eq
  refine Checked.dataEq (i := Kind.raw) (β := empty m) (σ := y) t b
    (clearLift u ok Kind.num) (nuTransparent LaverWA0.MoveLive.Source.top) eq ?_
  intro H _ step equation
  refine Checked.join equation (step _ _ _ order) ?_
  intro J stable up both
  have h := stable.convert both (read_abstract tab (LaverWA0.MoveLive.Source.parts u n) (empty m) x (.number i)).symm
  refine Checked.wrap (p := (LaverWA0.MoveLive.Source.parts u n).abstractFreeTop) (β := empty m) (σ := x)
    (.number i) trivial h ?_
  intro R _ back witness
  exact Checked.call rfl rfl (back _ _ _ (up _ _ _ (step _ _ _ (old _ _ _ caller)))) (.ret witness)

private theorem backward (u : Raw F) (n : Expr F .num) (wide : 2 ≤ V) :
    Scoped K Γ ((numeralMembers u n).imp (member u (nu n))) m V 3 (backwardCode Γ.length) := by
  have ok := valueTerm_all u
  unfold backwardCode
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine arrowIn (L := 0) (by rw [formulaRank,memberRank]; exact wide) ?_
  intro x s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,g⟩ := frame.uncons
  obtain ⟨v,rest,rfl,someMember,_⟩ := g.uncons
  change E s (.kont ((atForm m (member u (nu n))).run x)) k at caller
  rw [LaverWA0.MoveLive.Source.membership x u n ok] at caller
  refine Checked.shuffle (ys := [v,k]) rfl ?_
  refine Checked.openWitness (p := (LaverWA0.MoveLive.Source.parts u n).abstractFreeTop) (β := empty m) (σ := x)
    someMember ?_
  intro G stable old y w _ inst
  cases y with
  | number i =>
    let z : Tuple m (.num::F) := cons (.number i) x
    have pair := stable.convert inst (read_abstract tab (LaverWA0.MoveLive.Source.parts u n) (empty m) x (.number i))
    refine Checked.fields pair ?_
    intro H _ before l r eq order
    refine Checked.equate (β := empty m) (σ := z) (j := 0) (u.weakenFree Kind.num) (nu LaverWA0.MoveLive.Source.top)
      (clearLift u ok Kind.num) (nuTransparent _) rfl eq ?_
    intro same
    have hit : raw x u = .raw (.numeral i) :=
      (raw_lift x (.number i) u).symm.trans (same.trans (nu_eval z LaverWA0.MoveLive.Source.top))
    rw [hit] at caller
    refine Checked.shuffle (ys := [r]) rfl ?_
    refine LaverWA0.MoveLive.Source.useLess z LaverWA0.MoveLive.Source.top (n.weakenFree Kind.num) order ?_
    intro J step bound _
    have lt : i < LaverWA0.MoveLive.Source.number x n := by
      unfold z at bound
      exact lt_of_lt_of_eq bound (LaverWA0.MoveLive.Source.oldNumber x i n)
    refine Checked.literal lt ?_
    intro R _ up receipt
    exact Checked.call rfl rfl (up _ _ _ (step _ _ _ (before _ _ _ (old _ _ _ caller)))) (.ret receipt)

theorem nuMembers (u : Raw F) (n : Expr F .num) (wide : 3 ≤ V) :
    Scoped K Γ (.iff (member u (nu n)) (numeralMembers u n)) m V 9 (membersCode Γ.length) := by
  apply iffPair.mpr
  refine pairIn (L := 3) (R := 3) ?_ (forward u n (by omega)) (backward u n (by omega))
  simp only [formulaRank,memberRank]
  exact wide

theorem small (a c : Raw F) (h : Record.small a c ∈ K) :
    Scoped K Γ (below a c) m V 0 (.mark (.call 1 [0])) := by
  have ha := valueTerm_all a
  have hc := valueTerm_all c
  intro x s E vs _ live _ book frame
  obtain ⟨k,rest,rfl,caller,_⟩ := frame.uncons
  have mark : IsSmallAt V (raw x a) (raw x c) := localFact (K := K) (x := x) (s := s) book h
  have owner : Within (s.coords 0) (raw x c) := (arg m c hc).live live
  have e : (atForm m (below a c)).run x = .small (raw x a) (raw x c) := by
    exact read_below x a c ha hc
  change E s (.kont ((atForm m (below a c)).run x)) k at caller
  rw [e] at caller
  refine Checked.mark mark owner ?_
  intro G _ old fact
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret fact)

/-- A numeral has no coordinates, including under every later transport. -/
theorem withNuSmall (active : ActiveCut K c) (n : Expr F .num)
    (child : Scoped (.small (nu n) c :: K) Γ q m V L code) : Scoped K Γ q m V L code := by
  intro x s E vs keep live money book frame
  refine child x s E vs keep live money ?_ frame
  intro fs t rows a member
  rcases List.mem_cons.mp member with rfl | old
  · have cut : IsCut V (raw ((space m F).act fs x) c) := by
      cases active with
      | declaration h => exact (book fs t rows _ h).1
      | outer h => exact (book fs t rows _ h).1
      | path h => exact book fs t rows _ h
    obtain ⟨p,e⟩ := cut
    exact .inr ⟨p,e,LaverWA0.MoveLive.Source.numeralWithin ((space m F).act fs x) n p⟩
  · exact book fs t rows a old

/-- Read an existing token and extend the book while retaining every address. -/
theorem remember (given : below x c ∈ Γ)
    (child : Scoped (.small x c :: K) Γ q m V L code) :
    Scoped K Γ q m V L (.shuffle [] 0 code) := by
  have hx := valueTerm_all x
  have hc := valueTerm_all c
  intro σ s E vs keep live paid book frame
  obtain ⟨k,rest,rfl,caller,tail⟩ := frame.uncons
  have found := List.mem_map_of_mem (f := fun a : Family (space m F) => a.run σ)
    (List.mem_map_of_mem (f := atForm m) given)
  obtain ⟨j,v,lookup,value⟩ := tail.cellAt found
  change E s ((atForm m (below x c)).run σ) v at value
  rw [read_below σ x c hx hc] at value
  refine Checked.reveal (xs := k::rest) (j := j+1) lookup value ?_
  intro known
  refine child σ s E (k::rest) keep live paid ?_ (.cons caller tail)
  intro fs t rows a hit
  rcases List.mem_cons.mp hit with rfl | old
  · have owner : Within (s.coords 0) (raw σ c) := (arg m c hc).live live
    have moved := known.keep owner (fun j _ => rows j (Nat.le_of_lt_succ j.isLt))
    have ex : raw ((space m F).act fs σ) x = rename tab fs (raw σ x) :=
      (arg m x hx).commute fs σ
    have ec : raw ((space m F).act fs σ) c = rename tab fs (raw σ c) :=
      (arg m c hc).commute fs σ
    change MoveLiveNest.IsSmallAt V (raw ((space m F).act fs σ) x) (raw ((space m F).act fs σ) c)
    rw [ex,ec]
    exact moved
  · exact book fs t rows a old

def transCode (n : Nat) : Op :=
  lambda n (lambda (n+1) (.shuffle [] 0 (.shuffle [] 0 (.mark (.call 1 [0])))))

theorem belowTrans (u a c : Raw F) (wide : 4 ≤ V) :
    Scoped K Γ ((below u a).imp ((below a c).imp (below u c))) m V 6
      (transCode Γ.length) := by
  unfold transCode
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine arrowIn (L := 3) wide ?_
  refine arrowIn (L := 0) (show 2 ≤ V by omega) ?_
  apply remember (x := u) (c := a) (.tail _ (.head _))
  apply remember (x := a) (c := c) (.head _)
  intro σ s E vs _ live _ book frame
  obtain ⟨k,_,rfl,caller,_⟩ := frame.uncons
  have ctx : BookAt (.small a c :: .small u a :: K) σ s := book
  have first : IsSmallAt V (raw σ u) (raw σ a) :=
    localFact (a := .small u a) ctx (.tail _ (.head _))
  have second : IsSmallAt V (raw σ a) (raw σ c) := localFact (a := .small a c) ctx (.head _)
  have owner : Within (s.coords 0) (raw σ c) := (arg m c (valueTerm_all _)).live live
  change E s (.kont ((atForm m (below u c)).run σ)) k at caller
  rw [read_below σ u c (valueTerm_all _) (valueTerm_all _)] at caller
  refine Checked.mark (first.trans second) owner ?_
  intro G _ old result
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret result)

def projectCode (n : Nat) : Op := lambda n (.rawSmall 1 (.call 1 [0]))

/-- Extract the literal smallness certificate from any actual receipt. -/
theorem rawSmall (u a : Raw F) (wide : 2 ≤ V) :
    Scoped K Γ ((member u a).imp (below u a)) m V 3 (projectCode Γ.length) := by
  unfold projectCode
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  refine arrowIn (L := 0) wide ?_
  intro σ s E vs _ _ _ _ frame
  obtain ⟨k,_,rfl,caller,g⟩ := frame.uncons
  obtain ⟨v,_,rfl,memberProof,_⟩ := g.uncons
  change E s (.kont ((atForm m (below u a)).run σ)) k at caller
  change E s ((atForm m (member u a)).run σ) v at memberProof
  rw [read_below σ u a (valueTerm_all _) (valueTerm_all _)] at caller
  rw [read_member σ u a (valueTerm_all _) (valueTerm_all _)] at memberProof
  refine Checked.rawSmall rfl memberProof ?_
  intro G _ old result
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret result)

end Q5Bounds.Q5.Lower.RawAtoms
