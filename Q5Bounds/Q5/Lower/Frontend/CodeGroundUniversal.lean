import Q5Bounds.Q5.Lower.Frontend.CodeGroundBinders

/-! # Conversion of a universal with a guarding antecedent -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (extendAt)
open MatrixEval (Arg)
open Link.Accept (push)
open SetArithmetic (Slots)
open Line (read)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private Positive.renameRep from Q5Bounds.Q5.Lower.Frontend.CodePositiveCover
open private Positive.tokenRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames
open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.CheckChild.consume from Q5Bounds.Q5.Lower.Frontend.CodeCheckChild
open Proof
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {p q : FormB (N::B)}

open private atFresh bodyRank newName domainAt from Q5Bounds.Q5.Lower.Frontend.CodeGroundBinders

private theorem allStep (s : Slots B [] n) (p q : FormB (N::B)) :
    size s.bind p + 3 ≤ size s (.forallE N (p.imp q)) ∧
    size s.bind q + 3 ≤ size s (.forallE N (p.imp q)) ∧
    cost p + 2 ≤ cost (.forallE N (p.imp q)) ∧ cost q + 2 ≤ cost (.forallE N (p.imp q)) := by
  unfold size cost
  simp only [SetArithmetic.formula,depth,NumericalEndpoint.translate,formulaRank]
  omega

private theorem allShape (σ : Sub B F) (p q : FormB (N::B)) :
    ((numeric (extended σ) p).imp (numeric (extended σ) q)).forallFreeTop (σ:=language) Kind.num =
      numeric σ (.forallE N (p.imp q)) := by
  change (numeric (extended σ) (p.imp q)).forallFreeTop (σ:=language) Kind.num = _
  rw [← atFresh,Formula.forallFreeTop_openBoundTop]
  rfl

private theorem readEvery (m : Match Γ s w σ d) (h : Small s (.forallE N (p.imp q)))
    (g : Protects p) (a : Agreement p) (b : Agreement q) :
    Deduction Γ ((raw s w (.forallE N (p.imp q))).imp (numeric σ (.forallE N (p.imp q))))
      budget (d + charge s (.forallE N (p.imp q))) := by
  let r := raw s w (.forallE N (p.imp q))
  let v := numeric (extended σ) p
  let z := numeric (extended σ) q
  have l : formulaRank r + 32 ≤ budget := h.left w
  obtain ⟨hs,ht,hc,hd⟩ := allStep s p q
  unfold Small at h
  have pr : formulaRank v = cost p := CodeReadout.rank_plug _ _
  have qr : formulaRank z = cost q := CodeReadout.rank_plug _ _
  have y := ((m.weaken r).lift .num).weaken v
  let U := guard (name (F:=.num :: F) .here)
  have yr : formulaRank U = 11 := rfl
  have ig := g y.guards s.bind (number .here)
    (by change formulaRank v + 16 ≤ budget; omega) (Line.CheckChild.assume .here)
  have u := y.weaken U
  have j := newName u .here (Line.CheckChild.assume .here)
  have dom := u.context.domain .here (Line.CheckChild.assume .here)
  have f := (a j (by unfold Small; omega)).write.mp (Line.CheckChild.assume (k:=budget)
    (d:=0) (.there .here))
  let w' := fun i => (w i).weakenFree Kind.num
  rw [← domainAt w' (name .here)] at dom
  let Δ := U :: v :: liftHyps .num (r :: Γ)
  have rr : Deduction Δ (r.weakenFree Kind.num) budget 0 :=
    Line.CheckChild.assume (.there (.there .here))
  unfold r raw at rr
  rw [Line.read_ambient,Link.Accept.Natural.shift,← Line.read_ambient,SetArithmetic.formula] at rr
  have all := Line.CheckChild.applyAll (x:=name .here)
    (by change 34 + 4 * size s (.forallE N (p.imp q)) ≤ budget; omega)
    rr (Line.CheckChild.assume (d:=0) .here)
  have step := (b j (by unfold Small; omega)).read.mp ((all.mp dom).mp f)
  change Deduction Δ z _ _ at step
  change Deduction _ U _ _ at ig
  rw [← allShape]
  change Deduction Γ (r.imp ((v.imp z).forallFreeTop Kind.num)) _ _
  apply (ig.cut step).intro.allI.intro.enlarge
  · simp only [formulaRank,formulaRank_all,← Nat.add_max_add_right,Nat.max_le]; omega
  · unfold charge; omega

private theorem writeEvery (m : Match Γ s w σ d) (h : Small s (.forallE N (p.imp q)))
    (a : Agreement p) (b : Agreement q) :
    Deduction Γ ((numeric σ (.forallE N (p.imp q))).imp (raw s w (.forallE N (p.imp q))))
      budget (d + charge s (.forallE N (p.imp q))) := by
  let t := numeric σ (.forallE N (p.imp q))
  have l : formulaRank t + 32 ≤ budget := h.right σ
  obtain ⟨hs,ht,hc,hd⟩ := allStep s p q
  unfold Small at h
  have first := m.weaken t
  have j := first.represented p
  have u := (a j (by unfold Small; omega)).read.mp (first.rawAt p)
  let Δ := inner (t::Γ) s w p
  let τ : Sub B (.num::.raw::F) := raised .num (raised .raw σ)
  have v : Deduction Δ ((t.weakenFree Kind.raw).weakenFree Kind.num) budget 0 :=
    Line.CheckChild.assume (.there (.there (.there (.there .here))))
  unfold t at v
  rw [numericLift,numericLift] at v
  change Deduction Δ (.forallE .num (body τ (p.imp q))) budget 0 at v
  have g := v.allEBound (number .here)
  rw [show (body τ (p.imp q)).instantiateTop (number .here) =
      numeric (extended (raised .raw σ)) (p.imp q) from Root.plug_open _ _ _] at g
  have step := (b j (by unfold Small; omega)).write.mp (g.mp u)
  let Q := raw s.bind (Link.Accept.push w) q
  have oq : formulaRank Q + 32 ≤ budget := Small.left (s:=s.bind) (p:=q)
    (by unfold Small; omega) _
  have super : formulaRank (body τ (p.imp q)) + 4 ≤ budget := by
    rw [bodyRank]
    simp only [cost,NumericalEndpoint.translate,formulaRank] at hc hd h ⊢
    omega
  have e := takeRepresentative first p (a:=Q) (by omega)
    (e:=d+max (charge s.bind p) (charge s.bind q)+16)
    (by
      unfold Q raw
      rw [Line.read_ambient,Link.Accept.Natural.shift,← Line.read_ambient]
      exact step.enlarge (by omega) (by omega))
  let P := raw s.bind (Link.Accept.push w) p
  let D := Line.read (VonNeumannArithmetic.number 0) (Link.Accept.push w)
  have rp : formulaRank P + 32 ≤ budget := Small.left (s:=s.bind) (p:=p)
    (by unfold Small; omega) _
  have rd : formulaRank D ≤ 16384 := by
    have eq : VonNeumannArithmetic.number (0 : Fin (n+1)) =
        SetArithmetic.rename (fun _ => 0) (VonNeumannArithmetic.number (0 : Fin 1)) := rfl
    unfold D
    rw [eq,Line.read_rename]
    exact (Line.read_rank _ _).trans (by decide +kernel)
  change Deduction (P :: D :: guard top :: liftHyps .raw (t::Γ)) Q _ _ at e
  rw [raw,SetArithmetic.formula,Line.Ground.readAll]
  change Deduction Γ (t.imp (((guard top).imp (D.imp (P.imp Q))).forallFreeTop Kind.raw)) _ _
  apply e.intro.intro.intro.allI.intro.enlarge
  · have k : 20000 ≤ budget := by decide
    simp only [formulaRank,formulaRank_all,rank_guard,← Nat.add_max_add_right,Nat.max_le]; omega
  · unfold charge; omega

theorem everyNumber (g : Protects p) (a : Agreement p) (b : Agreement q) :
    Agreement (.forallE N (p.imp q)) := by
  intro F Γ d n s w σ m h
  exact ⟨h.left w,h.right σ,readEvery m h g a b,writeEvery m h a b⟩

theorem ofTerms (t : ∀ {B : SortContext sig} (x : Arg B), TermAgreement x) : Core where
  equality x y := equality (t x) (t y)
  someNumber := someNumber
  everyNumber := everyNumber

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
