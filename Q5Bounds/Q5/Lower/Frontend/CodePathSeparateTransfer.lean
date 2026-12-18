import Q5Bounds.Q5.Lower.Frontend.CodePathSeparateOwner

noncomputable section
namespace Q5Bounds.Frontend.SetProof.PathSeparate
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up litRank)
open Compose (atRaw rConj rIff)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
open RawSeparate (atArg argShift)
open RawCollect (Inputs guardRank)
open private fwd iffIntro raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
variable {δ : Nat} {F G : Ctx} {Γ : Assumptions F} {k n d : Nat}
  {x y a b t : Idx F} {l : C F} {P : HF.Formula (n+1)} {σ : Fin n → Idx F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open RawCollect (packet memberAt lowerRank)

/-! ## Quotient membership -/

open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
open RawSeparate (matrix selectArg slots readAt)
open SetProof.Order (EqEnv)

private theorem changeArg (P : HF.Formula (n+1)) (small : depth P ≤ (1000+δ))
    (i j : Fin (n+2)) (e : Deriv (matrix n) (.eq i j) (32768+4*δ) 5) :
    Deriv (matrix n) ((SetArithmetic.rename (selectArg n i) P).imp
      (SetArithmetic.rename (selectArg n j) P)) (32768+4*δ) (12074+12*δ) := by
  have h : EqEnv (matrix n) :=
    ⟨.tail _ (.head _),.tail _ (.tail _ (.head _)),
      .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have agree : Order.AtRank.Agree (32768+4*δ) (matrix n) (selectArg n i) (selectArg n j) 10 := by
    refine Fin.cases ⟨e.enlarge le_rfl (by omega),Order.AtRank.symm (by omega) h e⟩ ?_
    intro s
    have r := Order.AtRank.refl (k:=(32768+4*δ)) (by omega) h s.succ.succ
    exact ⟨r.enlarge le_rfl (by omega),r.enlarge le_rfl (by omega)⟩
  exact (Order.AtRank.congr h P (by omega) _ _ agree (by omega)).enlarge
    le_rfl (by omega)

theorem agreement (p : depth P ≤ (1000+δ))
    (a : Supply Γ (slots σ x y) (matrix n) (32768+4*δ) 15000) :
    Deduction Γ ((atArg P σ x).imp (atArg P σ y)) (32768+4*δ) (27074+12*δ) ∧
    Deduction Γ ((atArg P σ y).imp (atArg P σ x)) (32768+4*δ) (27074+12*δ) := by
  have h : EqEnv (matrix n) :=
    ⟨.tail _ (.head _),.tail _ (.tail _ (.head _)),
      .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have u : Deriv (matrix n) (.eq 0 1) (32768+4*δ) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (by omega) le_rfl
  have f := (changeArg P p 0 1 (u.enlarge le_rfl (by omega))).transport le_rfl a
  have r := (changeArg P p 1 0 (Order.AtRank.symm (by omega) h u)).transport le_rfl a
  rw [Line.read_imp,readAt P σ x y 0 x rfl,readAt P σ x y 1 y rfl,← Nat.add_assoc] at f r
  exact ⟨f,r⟩

def Live (Γ : Assumptions F) (x : Idx F) := Nonempty (Ref Γ (guard (nm x)))

theorem Live.proof (h : Live Γ x) : Deduction Γ (guard (nm x)) 100 0 := by
  obtain ⟨r⟩ := h
  exact (Deduction.hyp r).enlarge (by omega) le_rfl

theorem Live.lift (h : Live Γ x) : Live (liftHyps .raw Γ) (up x) := by
  obtain ⟨r⟩ := h
  have u := raiseRef r
  rw [Line.Gen.wkGuard] at u
  exact ⟨u⟩

theorem Live.weaken (h : Live Γ x) (p : Form F) : Live (p :: Γ) x := by
  obtain ⟨r⟩ := h
  exact ⟨.there r⟩

theorem Live.push (h : Live Γ x) (p : Form (.raw :: F)) :
    Live (p :: liftHyps .raw Γ) (up x) :=
  h.lift.weaken _

def target (P : HF.Formula (n+1)) (σ : Fin n → Idx F) (a x : Idx F) :=
  both (mem x a) (atArg P σ x)

theorem targetRank (p : depth P ≤ (1000+δ)) (σ : Fin n → Idx F) (a x : Idx F) :
    formulaRank (target P σ a x) ≤ (4030+4*δ) := by
  have u := argRank p σ x
  have v := memRank x a
  simp only [target,both,formulaRank]; omega

theorem bothAt {p q : Form F} (rp : formulaRank p ≤ (4100+4*δ)) (rq : formulaRank q ≤ (4100+4*δ))
    (h : Deduction Γ p (32768+4*δ) d) (i : Deduction Γ q (32768+4*δ) d) :
    Deduction Γ (both p q) (32768+4*δ) (d+4) := by
  have r : Deduction (p.imp (q.imp .falsum) :: Γ) (p.imp (q.imp .falsum)) 0 0 := .hyp .here
  apply ((r.mp (h.weaken _)).mp (i.weaken _)).intro.enlarge
  · simp only [formulaRank]; omega
  · omega

theorem readOwner (p : depth P ≤ (1000+δ)) (r : Ref Γ (owner P σ a b)) (x : Idx F) :
    Deduction Γ (point P σ a b x) (5961+4*δ) 1 := by
  have f := Deduction.hyp r
  unfold owner at f
  have v := f.allE (nm x)
  rw [atRaw,rPoint] at v
  apply v.enlarge _ le_rfl
  have t := pointRank p (up ∘ σ) (up a) (up b) .here
  omega

def raiseOwner (r : Ref Γ (owner P σ a b)) :
    Ref (liftHyps .raw Γ) (owner P (up ∘ σ) (up a) (up b)) := by
  have t := raiseRef r
  rw [Compose.weaken,rOwner] at t
  exact t

theorem fromPoint (p : depth P ≤ (1000+δ)) (r : Ref Γ (owner P σ a b))
    (i : Deduction Γ (lit t b) 100 1) :
    Deduction Γ (lit t a) (5961+4*δ) 7 ∧ Deduction Γ (atArg P σ t) (6000+4*δ) 7 := by
  have c := readOwner p r t
  unfold point at c
  have y := (fwd c).mp i
  have z := argRank p σ t
  unfold select at y
  constructor
  · apply y.left.enlarge _ (by omega)
    simp only [formulaRank,litRank]; omega
  · apply y.right.enlarge _ (by omega)
    simp only [formulaRank,litRank]; omega

private theorem liveChild (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (g : Deduction Γ (guard (nm a)) 100 0)
    (m : Deduction Γ (lit t a) (5961+4*δ) 7) : Deduction Γ (guard (nm t)) (5961+4*δ) 66 := by
  have ind := Local.RankStep.hereditaryChildren (F:=F) (Γ:=Γ) small short
  unfold hereditary at ind
  have h : Deduction Γ (((lit .here (up a)).imp (guard top)).forallFreeTop Kind.raw)
      100 64 := by
    apply ((ind.allE (nm a)).mp g).enlarge (of_decide_eq_true rfl) le_rfl
  apply ((h.allE (nm t)).mp m).enlarge _ le_rfl
  apply max_le le_rfl _
  exact Nat.le_trans (of_decide_eq_true rfl) (Nat.le_add_right 5961 _)

theorem guardOwner {Ξ : Assumptions (.raw :: F)} {a : Idx (.raw :: F)}
    {σ : Fin n → Idx (.raw :: F)}
    (p : depth P ≤ (1000+δ)) (small : F.length+2 ≤ 20) (short : Ξ.length+1 ≤ 20)
    (i : Ref Ξ (owner P σ a .here)) (ga : Live Ξ a) :
    Deduction Ξ (guard top) (6000+4*δ) 80 := by
  let z := lit .here (up (.here : Idx (.raw :: F)))
  let Δ := z :: liftHyps .raw Ξ
  have m : Deduction Δ z 100 1 := (Deduction.hyp .here).enlarge (by omega) (by decide)
  have j : Ref Δ (owner P (up ∘ σ) (up a) (up .here)) := .there (raiseOwner i)
  have l := (fromPoint p j m).1
  have live := liveChild (by simpa using small)
    (by simpa only [Δ,List.length_cons,liftHyps,List.length_map] using short)
    (ga.push z).proof l
  have c : Deduction Ξ (Local.RankStep.guardedChildren F) (6000+4*δ) 68 := by
    apply live.intro.allI.enlarge _ le_rfl
    simp only [z,formulaRank,guardRank,litRank]; omega
  have r : Deduction (Local.RankStep.guardedChildren F :: Ξ) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by omega) (by decide))
  apply (c.cut r).enlarge _ (by decide)
  have d : formulaRank (Local.RankStep.guardedChildren F) ≤ 100 := of_decide_eq_true rfl
  rw [formulaRank,guardRank]; omega

private theorem supply (l : RawSeparate.Laws Γ d) (len : d ≤ 15000) (σ : Fin n → Idx F) (h : RawSeparate.Live Γ σ)
    (gx : Deduction Γ (guard (nm x)) 100 100)
    (gy : Deduction Γ (guard (nm y)) (5961+4*δ) 100)
    (e : Deduction Γ (ep x y) 100 1) : Supply Γ (slots σ x y) (matrix n) (32768+4*δ) 15000 := by
  constructor
  · refine Fin.cases (gx.enlarge (by omega) (by decide))
      (Fin.cases (gy.enlarge (by omega) (by decide)) ?_)
    intro i
    exact (h i).enlarge (by omega) (by decide)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [Line.read_ambient]
      change Deduction Γ (RawEventualHeredity.nameEquality (nm x) (nm y)) _ _
      rw [Quot.Move.eqAt]
      exact e.enlarge (by omega) (by decide)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [Order.closed,Line.read_rename,Line.read_ambient,
      show slots σ x y ∘ (Fin.elim0 : Fin 0 → Fin (n+2)) = Fin.elim0 from
        funext fun i => i.elim0]
    exact (l _ hq).enlarge (by omega) len

theorem transfer (p : depth P ≤ (1000+δ))
    (laws : RawSeparate.Laws Γ d) (le : d ≤ 15000)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20)
    (ga : Live Γ a) (gx : Live Γ x) (hσ : ∀ j, Live Γ (σ j))
    (m : Deduction Γ (lit t a) (5961+4*δ) 7) (e : Deduction Γ (ep x t) 100 1) :
    Deduction Γ ((atArg P σ x).imp (atArg P σ t)) (32768+4*δ) (27074+12*δ) ∧
    Deduction Γ ((atArg P σ t).imp (atArg P σ x)) (32768+4*δ) (27074+12*δ) := by
  have v := liveChild small short ga.proof m
  exact agreement p (supply (δ:=δ) laws le σ (fun j => (hσ j).proof)
    (gx.proof.enlarge le_rfl (by omega)) (v.enlarge le_rfl (by omega)) e)

theorem put (b x : Idx F) {Ξ : Assumptions (.raw :: F)}
    (m : Deduction Ξ (lit .here (up b)) (32768+4*δ) (27077+12*δ))
    (e : Deduction Ξ (ep (up x) .here) 100 1) :
    Deduction Ξ ((mem x b).weakenFree Kind.raw) (32768+4*δ) (27080+12*δ) := by
  rw [memOpen]
  have v : Deduction Ξ (Quot.pick x b) (32768+4*δ) (27079+12*δ) := by
    apply (m.andI e).enlarge _ (by omega)
    have z := epRank (up x) (.here : Idx (.raw :: F))
    simp only [formulaRank,litRank]; omega
  obtain ⟨u,ur,uh⟩ := v
  refine ⟨u.exIHere,?_,?_⟩
  · erw [rank_exIHere]
    have a := pickRank x b
    simp only [sortRank] at ur ⊢
    omega
  · erw [height_exIHere]; omega

theorem pointIn (p : depth P ≤ (1000+δ)) (r : Ref Γ (owner P σ a b))
    (m : Deduction Γ (lit t a) 100 1) (v : Deduction Γ (atArg P σ t) (32768+4*δ) (27075+12*δ)) :
    Deduction Γ (lit t b) (32768+4*δ) (27077+12*δ) := by
  have i := readOwner p r t
  unfold point at i
  apply (i.backward.mp (m.andI v)).enlarge _ (by omega)
  have u := argRank p σ t
  simp only [formulaRank,litRank,select]; omega

section
variable (p : depth P ≤ (1000+δ))
  (laws : RawSeparate.Laws Γ d) (le : d+3 ≤ 15000)
  (small : F.length+1 ≤ 20) (short : Γ.length+2 ≤ 20)
  (ga : Live Γ a) (gx : Live Γ x) (hσ : ∀ j, Live Γ (σ j))
  (r : Ref Γ (owner P σ a b))

include p laws le small short ga gx hσ r

theorem outgoing :
    Deduction Γ ((mem x b).imp (target P σ a x)) (32768+4*δ) (27089+12*δ) := by
  let q := mem x b
  let Δ := Quot.pick x b :: liftHyps .raw (q :: Γ)
  have g : Deduction (q :: Γ) (mem x b) (32768+4*δ) 0 :=
    (Deduction.hyp .here).enlarge (by omega) le_rfl
  have m := RawUnion.litOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up b) .here
  have e := RawUnion.eqOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up b) .here
  have j : Ref Δ (owner P (up ∘ σ) (up a) (up b)) := .there (raiseOwner (.there r))
  obtain ⟨l,y⟩ := fromPoint p j m
  have h := ((laws.weaken q).lift .raw).weaken (Quot.pick x b)
  have t := transfer p h le small
    (by simpa only [liftHyps,List.length_map,List.length_cons] using short)
    ((ga.weaken q).push _) ((gx.weaken q).push _) (σ:=up ∘ σ)
    (fun i => ((hσ i).weaken q).push _) l e
  have a' := (t.2.mp y).enlarge (show _ ≤ (32768+4*δ) from by omega) (show _ ≤ (27080+12*δ) from by omega)
  have b' := put (δ:=δ) a x (l.enlarge (by omega) (by omega)) e
  have u : Deduction Δ ((target P σ a x).weakenFree Kind.raw) (32768+4*δ) (27084+12*δ) := by
    change Deduction Δ (both ((mem x a).weakenFree Kind.raw)
      ((atArg P σ x).weakenFree Kind.raw)) _ _
    rw [argShift]
    refine (bothAt (δ:=δ) ?_ ((argRank p _ _).trans (by omega)) b' a').enlarge le_rfl (by omega)
    rw [formulaRank_weaken]
    exact (memRank ..).trans (by omega)
  rw [memOpen] at g
  apply (g.exE (q:=target P σ a x) (b:=Quot.pick x b) u).intro.enlarge _ (by omega)
  have c := targetRank p σ a x
  have f := pickRank x b
  have k := memRank x b
  simp only [q,formulaRank]; omega

theorem incoming :
    Deduction Γ ((target P σ a x).imp (mem x b)) (32768+4*δ) (27089+12*δ) := by
  let q := target P σ a x
  let Δ := Quot.pick x a :: liftHyps .raw (q :: Γ)
  have g : Deduction (q :: Γ) (target P σ a x) (32768+4*δ) 0 :=
    (Deduction.hyp .here).enlarge (by omega) le_rfl
  obtain ⟨h₁,h₂⟩ := ForcedFinish.Link.Convert.get (p:=mem x a) (q:=atArg P σ x)
    (show formulaRank (target P σ a x)+16 ≤ (32768+4*δ) from
      (Nat.add_le_add_right (targetRank p σ a x) 16).trans (by omega)) g
  have m := RawUnion.litOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up a) .here
  have e := RawUnion.eqOfPick (Γ:=Δ) (z:=up x) (t:=.here) (b:=up a) .here
  have j : Ref Δ (owner P (up ∘ σ) (up a) (up b)) := .there (raiseOwner (.there r))
  have h := ((laws.weaken q).lift .raw).weaken (Quot.pick x a)
  have t := transfer p h le small
    (by simpa only [liftHyps,List.length_map,List.length_cons] using short)
    ((ga.weaken q).push _) ((gx.weaken q).push _) (σ:=up ∘ σ)
    (fun i => ((hσ i).weaken q).push _) (m.enlarge (by omega) (by decide)) e
  have z := (h₂.lift .raw).weaken (Quot.pick x a)
  rw [argShift] at z
  have l := pointIn p j m ((t.1.mp z).enlarge (by omega) (by omega))
  have u := put (δ:=δ) b x l e
  rw [memOpen] at h₁
  apply (h₁.exE (q:=mem x b) (b:=Quot.pick x a) u).intro.enlarge _ (by omega)
  have c := targetRank p σ a x
  have f := pickRank x a
  have k := memRank x b
  simp only [q,formulaRank]; omega

end


end Q5Bounds.Frontend.SetProof.PathSeparate
end
