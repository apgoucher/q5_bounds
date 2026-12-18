import Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection
import Q5Bounds.Q5.Lower.Frontend.CodeSetDeductions

/-! # Changing from numerical to raw witnesses and back -/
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

private theorem shiftCover (k : Kind) :
    (Positive.coverage F).weakenFree k = Positive.coverage (k :: F) := by
  rw [Positive.coverage,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  let ρ : VariableRenaming (.raw :: F) (.raw :: k :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken k)
  let τ : Actual (.raw :: F) (.raw :: k :: F) := VariableSubstitution.of_renaming ρ
  have g : (guard (top : Raw (.raw :: F))).renameFree ρ = guard top := by
    rw [show (guard (top : Raw (.raw :: F))).renameFree ρ = inst (guard top) τ from
      (Formula.substituteMapped_of_renaming _ _).symm,subst_guard]
    rfl
  have a : (Positive.natural (top : Raw (.raw :: F))).renameFree ρ = Positive.natural top := by
    rw [show (Positive.natural (top : Raw (.raw :: F))).renameFree ρ = inst (Positive.natural top) τ
      from (Formula.substituteMapped_of_renaming _ _).symm,Positive.natural,Positive.natural,
      Line.read_ambient,Line.read_ambient,Local.substAmbient]
    rfl
  exact congrArg₂ Formula.imp g (congrArg₂ Formula.imp a (Positive.renameRep ρ .here))

private theorem shiftNatural (k : Kind) :
    (Guards.naturalLaw F).weakenFree k = Guards.naturalLaw (k::F) := by
  rw [Line.Gen.wk,Guards.naturalLaw,Reflection.substAll]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.num)
  let τ : Actual (.num::F) (.num::k::F) := VariableSubstitution.liftFree (σ:=language) Kind.num
    (VariableSubstitution.of_renaming (σ:=language) (VariableRenaming.weaken k))
  refine congrArg₂ Formula.imp (subst_guard (name .here) τ) ?_
  change inst (Positive.natural (name .here)) τ = Positive.natural (name .here)
  rw [Positive.natural,Positive.natural,Line.read_ambient,Line.read_ambient,Local.substAmbient]
  rfl

theorem Extension.cover (h : Extension Γ d) : Deduction Γ (Positive.coverage F) budget d := by
  induction h with
  | initial => exact Positive.coverFromOmega numeralSet
  | lift _ i ih =>
    have a := ih.lift i
    rw [shiftCover] at a
    exact a
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

theorem Extension.natural (h : Extension Γ d) : Deduction Γ (Guards.naturalLaw F) budget d := by
  induction h with
  | initial => exact Guards.naturalAtStart.enlarge (by decide) (by decide)
  | lift _ i ih =>
    have a := ih.lift i
    rw [shiftNatural] at a
    exact a
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

theorem Match.push {u : Raw F} {x : Root.Num F} (m : Match Γ s w σ d)
    (a : Deduction Γ (guard u) budget d) (b : Deduction Γ (Guards.I x) budget d)
    (c : Deduction Γ (nameEquality u (nu x)) budget d) :
    Match Γ s.bind (Fin.cases u w) (extendAt σ x) d := by
  refine ⟨m.context,?_,?_,?_⟩
  · intro i; cases i with
    | here => exact a
    | there i => exact m.hereditary i
  · intro i; cases i with
    | here => exact b
    | there i => exact m.numerical i
  · intro i; cases i with
    | here => exact c
    | there i => exact m.equal i

def opened (Γ : Assumptions F) (s : Slots B [] n) (w : Fin n → Raw F) (p : FormB (N::B)) :=
  raw s.bind (Link.Accept.push w) p :: Link.Accept.step Γ w

def inner (Γ : Assumptions F) (s : Slots B [] n) (w : Fin n → Raw F) (p : FormB (N::B)) :=
  Positive.bind (opened Γ s w p) .here

def raisedW (w : Fin n → Raw F) := fun i => ((Link.Accept.push w) i).weakenFree Kind.num
def extended (σ : Sub B F) : Sub (N::B) (.num::F) := extendAt (raised .num σ) (number .here)

theorem Match.represented (m : Match Γ s w σ d) (p : FormB (N::B)) :
    Match (inner Γ s w p) s.bind (raisedW w) (extended (raised .raw σ)) (d+6) := by
  let Δ := inner Γ s w p
  have t : Deduction Δ (Positive.token .here) 0 0 := .hyp .here
  have u := (((((m.lift .raw).weaken (guard top)).weaken
    (Line.read (VonNeumannArithmetic.number 0) (Link.Accept.push w))).weaken
    (raw s.bind (Link.Accept.push w) p)).lift .num).weaken (Positive.token .here)
  let v : Raw (.num::.raw::F) := .fvar (.there .here)
  have a : Deduction Δ (guard v) budget (d+6) :=
    Line.CheckChild.assume (.there (.there (.there .here)))
  have r := Link.Accept.Rep.erank v (name .here)
  have b : Deduction Δ (guard (name .here)) budget (d+6) := by
    unfold Positive.token at t
    apply t.left.enlarge
    · simp only [formulaRank,rank_guard,budget]
      unfold v at r
      omega
    · omega
  have c : Deduction Δ (nameEquality v (name .here)) budget (d+6) := by
    unfold Positive.token at t
    apply t.right.enlarge
    · simp only [formulaRank,rank_guard,budget]
      unfold v at r
      omega
    · omega
  have z := u.push (x:=number .here) a b c
  have eq : raisedW w = Fin.cases v (fun i => ((w i).weakenFree Kind.raw).weakenFree Kind.num) := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  rw [eq]
  exact z

theorem Match.rawAt (_m : Match Γ s w σ d) (p : FormB (N::B)) :
    Deduction (inner Γ s w p) (raw s.bind (raisedW w) p) budget (d+6) := by
  have x : Deduction (opened Γ s w p) (raw s.bind (Link.Accept.push w) p) 0 0 := .hyp .here
  have y := x.lift .num
  rw [raw,Line.read_ambient,Link.Accept.Natural.shift,← Line.read_ambient] at y
  exact (y.weaken (Positive.token .here)).enlarge (Nat.zero_le _) (show 0+1+1 ≤ d+6 by omega)

theorem takeRepresentative (m : Match Γ s w σ d) (p : FormB (N::B)) {a : Form (.raw::F)}
    (small : formulaRank a + 16 ≤ budget)
    (v : Deduction (inner Γ s w p) (a.weakenFree Kind.num) budget e) :
    Deduction (opened Γ s w p) a budget (max (d+7) (e+3)+1) := by
  have e₁ := (Positive.atFresh w m.context.cover).weaken (raw s.bind (Link.Accept.push w) p)
  apply (Deduction.exE (b:=Positive.token .here) (q:=a) e₁ v).enlarge _ le_rfl
  have t := Positive.tokenRank (F:=.raw::F) .here
  unfold budget at *
  omega

theorem Extension.domain (h : Extension Γ d) (i : Variable F Kind.num)
    (a : Deduction Γ (guard (name i)) budget d) :
    Deduction Γ (Positive.natural (name i)) budget (d+2) := by
  have t := h.natural
  unfold Guards.naturalLaw at t
  have z := t.allE (number i)
  have r : formulaRank (Positive.natural (name (F:=.num::F) .here)) ≤ 16384 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  let τ : Actual (.num::F) F := VariableSubstitution.instantiateFreeTop (σ:=language) (number i)
  have eq : inst ((guard (name (F:=.num::F) .here)).imp (Positive.natural (name .here))) τ =
      (guard (name i)).imp (Positive.natural (name i)) := by
    refine congrArg₂ Formula.imp (subst_guard (name .here) τ) ?_
    change inst (Positive.natural (name .here)) τ = _
    rw [Positive.natural,Positive.natural,Line.read_ambient,Line.read_ambient,Local.substAmbient]
    rfl
  have e : Deduction Γ ((guard (name i)).imp (Positive.natural (name i))) budget (d+1) := by
    rw [←eq]
    apply z.enlarge _ le_rfl
    simp only [formulaRank,rank_guard,budget]; omega
  exact (e.mp a).enlarge (max_le le_rfl le_rfl) (by omega)

private theorem rawEx (s : Slots B [] n) (w : Fin n → Raw F) (p : FormB (N::B)) :
    raw s w (.existsE N p) = Link.quantified (Link.both
      (Line.read (VonNeumannArithmetic.number 0) (Link.Accept.push w)) (raw s.bind (Link.Accept.push w) p)) := by
  rw [raw,SetArithmetic.formula]
  change (Line.read (.all (.imp (andF (VonNeumannArithmetic.number 0)
    (SetArithmetic.formula S s.bind p)) .bot)) w).imp .falsum = _
  rw [Line.Ground.readAll]
  rfl

def body (σ : Sub B F) (p : FormB (N::B)) : Formula language [.num] F :=
  (NumericalEndpoint.translate p).substituteMapped
    (VariableSubstitution.liftBound (σ:=language) Kind.num σ)
    (VariableSubstitution.weakenBound (σ:=language) Kind.num VariableSubstitution.empty)

private theorem bodyRank (σ : Sub B F) (p : FormB (N::B)) : formulaRank (body σ p) = cost p :=
  formulaRank_subst (NumericalEndpoint.translate p) (.map
    (VariableSubstitution.liftBound (σ:=language) Kind.num σ)
    (VariableSubstitution.weakenBound (σ:=language) Kind.num VariableSubstitution.empty))

private theorem exStep (s : Slots B [] n) (p : FormB (N::B)) :
    size s.bind p + 6 ≤ size s (.existsE N p) ∧ cost p ≤ cost (.existsE N p) := by
  constructor
  · unfold size
    rw [SetArithmetic.formula]
    change _ ≤ depth (ex (andF _ _))
    rw [depth_ex,depth_and]
    omega
  · simp only [cost,NumericalEndpoint.translate,formulaRank,sortRank]; omega

private theorem numIntro {u : Root.Num F} (h : cost p + 16 ≤ budget)
    (v : Deduction Γ (numeric (extendAt σ u) p) budget d) :
    Deduction Γ (numeric σ (.existsE N p)) budget (d+1) := by
  have z : (body σ p).instantiateTop u = numeric (extendAt σ u) p := Root.plug_open σ u p
  rw [← z] at v
  apply (Deduction.exIBound (body σ p) u v).enlarge _ le_rfl
  rw [bodyRank]
  change max budget (max 0 _ + 2) ≤ budget
  omega

theorem readSome (m : Match Γ s w σ d) (h : Small s (.existsE N p)) (a : Agreement p) :
    Deduction Γ ((raw s w (.existsE N p)).imp (numeric σ (.existsE N p)))
      budget (d + charge s (.existsE N p)) := by
  let r := raw s w (.existsE N p)
  let t := numeric σ (.existsE N p)
  have l : formulaRank r + 32 ≤ budget := h.left w
  have b : formulaRank t + 32 ≤ budget := h.right σ
  obtain ⟨hs,hc⟩ := exStep s p
  unfold Small at h
  have first := m.weaken r
  have u := a (first.represented p) (by unfold Small; omega)
  have z := u.read.mp (first.rawAt p)
  have g := numIntro (σ:=raised .num (raised .raw σ)) (u:=number .here)
    (p:=p) (by omega) (z.enlarge (max_le le_rfl le_rfl) le_rfl)
  let Δ := r :: Γ
  have e := takeRepresentative first p (a:=t.weakenFree Kind.raw)
    (by rw [formulaRank_weaken]; omega)
    (e:=max (d+1+6) (d+1+6+charge s.bind p)+1+1)
    (by unfold t; rw [numericLift,numericLift]; exact g)
  have pick : Deduction Δ r budget 0 := Line.CheckChild.assume .here
  unfold r at pick
  rw [rawEx] at pick
  have v := Line.CheckChild.consume (q:=t)
    (by rw [← rawEx]; change formulaRank r + 16 ≤ budget; omega)
    (by omega) pick e
  change Deduction Γ (r.imp t) _ _
  apply v.intro.enlarge
  · simp only [formulaRank]; omega
  · unfold charge; omega

private theorem atFresh (σ : Sub B F) (p : FormB (N::B)) :
    (body σ p).openBoundTop (σ:=language) Kind.num = numeric (extended σ) p := by
  have eq := numericLift .num σ (.existsE N p)
  change Formula.existsE (σ:=language) Kind.num ((body σ p).renameMapped
    (VariableRenaming.lift VariableRenaming.id) (VariableRenaming.weaken Kind.num)) =
    Formula.existsE (σ:=language) Kind.num (body (raised .num σ) p) at eq
  rw [VariableRenaming.lift_id] at eq
  have f : (body σ p).weakenFree (σ:=language) Kind.num = body (raised .num σ) p := by
    have inj (a b : Formula language [.num] (.num::F)) (e : Formula.existsE (σ:=language) Kind.num a = Formula.existsE (σ:=language) Kind.num b) :
        a = b := by cases e; rfl
    exact inj _ _ eq
  have openP := Formula.instantiateTop_weakenFree_abstractFreeTop (σ:=language) Kind.num
    ((body σ p).openBoundTop (σ:=language) Kind.num)
  rw [Formula.abstractFreeTop_openBoundTop,f] at openP
  rw [← openP]
  exact Root.plug_open _ _ _

private theorem newName (m : Match Γ s w σ d) (i : Variable F Kind.num)
    (a : Deduction Γ (guard (name i)) budget d) :
    Match Γ s.bind (Fin.cases (name i) w) (extendAt σ (number i)) (d+2) :=
  (m.raise (Nat.le_add_right _ 2)).push (a.enlarge le_rfl (by omega))
    (a.enlarge le_rfl (by omega)) (m.context.equality.identity a)

private theorem domainAt (w : Fin n → Raw F) (u : Raw F) :
    read (SetArithmetic.rename (fun _ => 0) S.domain) (Fin.cases u w) = Positive.natural u := by
  rw [Line.read_rename]
  rfl

theorem writeSome (m : Match Γ s w σ d) (h : Small s (.existsE N p))
    (g : Protects p) (a : Agreement p) :
    Deduction Γ ((numeric σ (.existsE N p)).imp (raw s w (.existsE N p)))
      budget (d + charge s (.existsE N p)) := by
  let r := raw s w (.existsE N p)
  let t := numeric σ (.existsE N p)
  let v := numeric (extended σ) p
  have l : formulaRank r + 32 ≤ budget := h.left w
  have b : formulaRank t + 32 ≤ budget := h.right σ
  obtain ⟨hs,hc⟩ := exStep s p
  unfold Small at h
  have pr : formulaRank v = cost p := CodeReadout.rank_plug _ _
  have y := ((m.weaken t).lift .num).weaken v
  let U := guard (name (F:=.num :: F) .here)
  have yr : formulaRank U = 11 := rfl
  have z := g y.guards s.bind (number .here)
    (by change formulaRank v + 16 ≤ budget; omega) (Line.CheckChild.assume .here)
  have u := y.weaken U
  have j := newName u .here (Line.CheckChild.assume .here)
  have domain := u.context.domain .here (Line.CheckChild.assume .here)
  have f := (a j (by unfold Small; omega)).write.mp (Line.CheckChild.assume (k:=budget)
    (d:=0) (.there .here))
  let w' := fun i => (w i).weakenFree Kind.num
  let w₁ : Fin (n+1) → Raw (.num::F) := Fin.cases (name (F:=.num::F) .here) w'
  rw [← domainAt w' (name .here)] at domain
  have dep : 34 + 4 * depth (ex (andF (SetArithmetic.rename (fun _ => 0) S.domain)
      (SetArithmetic.formula S s.bind p))) ≤ budget := by
    change 34 + 4 * size s (.existsE N p) ≤ budget
    omega
  have pair := Line.CheckChild.pairI (ρ:=w₁) (p:=SetArithmetic.rename (fun _ => 0) S.domain)
    (q:=SetArithmetic.formula S s.bind p) (by rw [depth_ex] at dep; omega)
    domain (f.enlarge (max_le le_rfl le_rfl) le_rfl)
  have out := Line.CheckChild.exI (ρ:=w') (x:=name .here) dep
    (Line.CheckChild.assume (d:=0) .here) pair
  have rawShift : r.weakenFree Kind.num = raw s w' (.existsE N p) := by
    unfold r raw
    rw [Line.read_ambient,Link.Accept.Natural.shift,← Line.read_ambient]
  have step : Deduction (v :: liftHyps .num (t::Γ)) (r.weakenFree Kind.num) budget
      (d + charge s (.existsE N p) - 8) := by
    have bound : formulaRank (raw s w' (.existsE N p)) + 32 ≤ budget := by
      rw [← rawShift,formulaRank_weaken]; exact l
    rw [rawShift]
    change Deduction _ (raw s w' (.existsE N p)) _ _ at out
    change Deduction _ U _ _ at z
    apply (z.cut out).enlarge
    · simp only [formulaRank]; omega
    · unfold charge; omega
  have shape : v.existsFreeTop (σ:=language) Kind.num = t := by
    unfold v
    rw [← atFresh,Formula.existsFreeTop_openBoundTop]
    rfl
  have src : Deduction (t::Γ) (v.existsFreeTop Kind.num) budget 0 := by
    rw [shape]; exact Line.CheckChild.assume .here
  change Deduction Γ (t.imp r) _ _
  apply (Deduction.exE (b:=v) (q:=r) src step).intro.enlarge
  · simp only [formulaRank]; omega
  · unfold charge; omega

theorem someNumber (g : Protects p) (a : Agreement p) : Agreement (.existsE N p) := by
  intro F Γ d n s w σ m h
  exact ⟨h.left w,h.right σ,readSome m h a,writeSome m h g a⟩

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
