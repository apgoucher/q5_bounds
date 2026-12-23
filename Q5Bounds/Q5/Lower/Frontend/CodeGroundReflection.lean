import Q5Bounds.Q5.Lower.Frontend.CodeGroundConversion
import Q5Bounds.Q5.Lower.Frontend.CodeGroundOrder

/-! # Irreflexivity of quotient membership and reflection of numerical equality

The minimal-counterexample argument uses hereditary induction on raw
names. The numerical comparison uses PA with one numerical parameter. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d e : Nat}

abbrev noSelf : HF.Formula 0 := .all (.imp (.mem 0 0) .bot)

section
open CodeInduction.Quot
private abbrev U := Kind.raw :: base
private abbrev V := Kind.raw :: U
private abbrev X : CodeInduction.Quot.R U := .here
private abbrev Y : CodeInduction.Quot.R V := .there .here
private abbrev Z : CodeInduction.Quot.R V := .here
private abbrev two := liftHyps .raw (liftHyps .raw start)
private def safe (F : Ctx) : Form (.raw :: F) := (mem .here .here).imp .falsum
private abbrev setup := children (safe base) :: liftHyps .raw start
private abbrev inside := mem X X :: setup
private abbrev branch := pick X X :: liftHyps .raw inside

private theorem safeRank (F : Ctx) : formulaRank (safe F) ≤ 32 := by
  have r := memRank (F:=.raw::F) .here .here
  simp only [safe,formulaRank]
  omega

private theorem moved : Deduction two ((mem Z Y).imp ((ep Y Z).imp (mem Z Z))) 16000 14102 := by
  let Δ := ep Y Z :: mem Z Y :: two
  have ps : Compose.Pairs Δ 130 :=
    ((Compose.liftPairs .raw (Compose.liftPairs .raw Positive.NumeralSet.pairsStart)).weaken _).weaken _
  have h := Move.container (Γ:=Δ) (x:=Y) (y:=Z) (u:=Z) ps
    (by decide) (by decide +kernel) .here (.there .here)
  unfold Δ at h
  apply h.intro.intro.enlarge _ le_rfl
  have a := memRank Z Y
  have b := memRank Z Z
  have c := epRank Y Z
  simp only [formulaRank]
  omega

private theorem safeChild : underParam .raw (safe base) = safe U := by
  let ρ : VariableRenaming U V := VariableRenaming.lift (VariableRenaming.weaken Kind.raw)
  let σ : Actual U V := fun i => .fvar (ρ i)
  change ((quotientMember (nm X) (nm X)).renameFree ρ).imp .falsum = _
  rw [show (quotientMember (nm X) (nm X)).renameFree ρ =
    inst (quotientMember (nm X) (nm X)) σ from (@Formula.substituteMapped_of_renaming language [] U V (@ρ)
      (quotientMember (nm X) (nm X))).symm,
    subst_quotientMember]
  rfl

private theorem descend : Deduction (liftHyps .raw inside)
    ((lit Z Y).imp (safe U)) 16000 2 := by
  have h : Deduction inside (children (safe base)) 0 0 := .hyp (.there .here)
  unfold children at h
  have z := Local.Owner.opened h
  rw [safeChild] at z
  apply z.enlarge _ le_rfl
  have r := safeRank U
  change max 0 (formulaRank ((lit Z Y).imp (safe U)) + 3) ≤ _
  have q : formulaRank (lit Z Y) = 0 := rfl
  rw [formulaRank,q]
  omega

private theorem contradictionAtChild : Deduction branch .falsum 16000 14112 := by
  have t : Deduction branch ((lit Z Y).conj (ep Y Z)) 0 0 := .hyp .here
  have h : Deduction branch (lit Z Y) 16000 1 := by
    apply t.left.enlarge _ le_rfl
    have r : formulaRank (lit Z Y) = 0 := rfl
    have s := epRank Y Z
    simp only [formulaRank,r]
    omega
  have g : Deduction branch (ep Y Z) 16000 1 := by
    apply t.right.enlarge _ le_rfl
    have r : formulaRank (lit Z Y) = 0 := rfl
    have s := epRank Y Z
    simp only [formulaRank,r]
    omega
  have ps : Compose.Pairs branch 131 :=
    (((Compose.liftPairs .raw (Compose.liftPairs .raw Positive.NumeralSet.pairsStart)).weaken _).weaken _).weaken _
  have diag := Diagonal.reflexive Z (by decide) (by decide +kernel)
    (ps.enlarge le_rfl (by decide))
  have memZ := CodeInduction.Quot.put (h.enlarge le_rfl (show 1 ≤ 14000 by decide)) diag
  have m : Deduction branch ((mem Z Y).imp ((ep Y Z).imp (mem Z Z))) 16000 14105 :=
    ((moved.weaken _).weaken _).weaken _
  have neg := (descend.weaken (pick X X)).mp h
  unfold safe at neg
  exact (neg.mp ((m.mp memZ).mp g)).enlarge (by decide) (by decide)

private theorem progressiveSafe : Deduction start (progressive (safe base)) 16000 14120 := by
  have m : Deduction inside (mem X X) 0 0 := .hyp .here
  rw [memOpen] at m
  have n : Deduction inside .falsum 16000 14116 := by
    apply (Deduction.exE (b:=pick X X) (q:=.falsum) m contradictionAtChild).enlarge _ le_rfl
    have r := pickRank X X
    rw [formulaRank]
    omega
  unfold inside setup at n
  have z : Deduction (children (safe base) :: liftHyps .raw start) (safe base) 16000 14117 := by
    apply n.intro.enlarge _ le_rfl
    exact max_le le_rfl ((safeRank base).trans (by decide))
  apply z.intro.allI.enlarge _ (by decide)
  have r := safeRank base
  simp only [formulaRank,rank_children]
  omega

theorem irreflexive : Deduction start (Line.read noSelf Fin.elim0) 16000 14200 := by
  have law : Deduction start ((progressive (safe base)).imp (hereditary (safe base))) 16000 62 := by
    refine ⟨Proof.hereditaryInduction _,?_,?_⟩
    · apply (rank_hereditaryInduction _).trans
      have r := safeRank base
      have l : base.length ≤ 32 := by decide +kernel
      omega
    · rw [height_hereditaryInduction]
      decide +kernel
  rw [Line.read_ambient]
  exact (law.mp progressiveSafe).enlarge (by decide) (by decide)
end

section
open Root (Num zero succ plus lt)
open private Root.Eqn Root.inst Root.seq2 Root.lessOfAdd Root.zeroAdd Root.succAdd
  Root.addZero Root.trans Root.liftSucc Root.sym from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Calibrate.upTo from Q5Bounds.Q5.Lower.Frontend.CodeCalibrate

private def relation (x y : Num F) := (lt x (succ y)).disj (lt y x)
private def casesAt (x y : Num F) := ((lt x y).disj (.equal y x)).disj (lt y x)

private theorem ltNext (i j : Variable F Kind.num) (h : Ref Γ (lt (number i) (number j))) :
    Deduction Γ (lt (succ (number i)) (succ (number j))) 16 (Γ.length+34) := by
  let x : Num (.num :: F) := number (.there i)
  let y : Num (.num :: F) := number (.there j)
  let b := Formula.equal (plus x (succ top)) y
  let Δ := b :: liftHyps .num Γ
  have a : Root.Eqn Δ (plus x (succ top)) y 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have t := Root.trans (Root.succAdd x (succ top)) (Root.liftSucc a)
  have f : Deduction Δ (lt (succ x) (succ y)) 16 (Γ.length+30) := by
    unfold lt
    refine Deduction.exIBound (k:=16) _ (number .here) ?_
    apply t.enlarge le_rfl
    simp only [Δ,liftHyps,List.length_map,List.length_cons]
    omega
  apply (Deduction.exE (b:=b) (q:=lt (succ (number i)) (succ (number j)))
    (Deduction.hyp h) f).enlarge _ le_rfl
  change 16 ≤ 16
  decide

private theorem ltMore (i j : Variable F Kind.num) (h : Ref Γ (lt (number i) (number j))) :
    Deduction Γ (lt (number i) (succ (number j))) 16 10 := by
  let x : Num (.num :: F) := number (.there i)
  let y : Num (.num :: F) := number (.there j)
  let b := Formula.equal (plus x (succ top)) y
  have a : Root.Eqn (b :: liftHyps .num Γ) (plus x (succ top)) y 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  exact Deduction.exE (b:=b) (q:=lt (number i) (succ (number j)))
    (Deduction.hyp h) (Root.lessOfAdd (succ top) a)

private theorem ltEqual (i j : Variable F Kind.num)
    (h : Ref Γ (.equal (number i) (number j))) :
    Deduction Γ (lt (number i) (succ (number j))) 16 9 := by
  have a : Root.Eqn Γ (number i) (number j) 0 := (Deduction.hyp h).enlarge (by decide) le_rfl
  have z := Root.trans (Root.addZero (number i)) a
  exact (Root.lessOfAdd zero z).enlarge le_rfl (by decide)

private abbrev A : Ctx := [.num,.num]
private abbrev i : Variable A Kind.num := .here
private abbrev j : Variable A Kind.num := .there .here
private abbrev P := relation (number i) (number j)

private theorem initial : Deduction [] (P.instantiateFreeTop numZero) 16 100 := by
  have p := Root.lessOfAdd (number (F:=[.num]) .here)
    (Root.zeroAdd (Γ:=[]) (number .here))
  obtain ⟨t,r,h⟩ := p
  change Deduction [] (relation zero (number .here)) 16 100
  refine ⟨.orL t,?_,?_⟩
  · simp only [orL,rank]; exact max_le r (by decide)
  · simp only [orL,height]
    simp only [List.length_nil] at h
    exact Nat.succ_le_succ (max_le (h.trans (by decide)) (by decide))

private theorem increment : Deduction [P] (atSuccessor P) 16 100 := by
  let a := lt (number i) (succ (number j))
  let b := lt (number j) (number i)
  let c := lt (number i) (number j)
  let e := Formula.equal (number j) (number i)
  let h : Proof [P] (a.disj b) := .hyp .here
  obtain ⟨f,fr,fh⟩ := Calibrate.upTo (Γ:=[a,P]) i j
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  obtain ⟨l,lr,lh⟩ := ltNext (Γ:=[c,a,P]) i j .here
  obtain ⟨r,rr,rh⟩ := ltEqual (Γ:=[e,a,P]) j i .here
  obtain ⟨v,vr,vh⟩ := ltMore (Γ:=[b,P]) j i .here
  change Deduction [P] (relation (succ (number i)) (number j)) 16 100
  refine ⟨h.orE (f.orE l.orL r.orR) v.orR,?_,?_⟩
  · simp only [orE,orL,orR,rank,h,relation,a,b,c,e,lt,numLess,formulaRank,
      sortRank,← Nat.add_max_add_right,Nat.max_le]
    repeat' apply And.intro
    all_goals first | exact fr | exact lr | exact rr | exact vr | decide
  · have hh : h.height = 0 := rfl
    simp only [List.length_cons,List.length_nil] at fh lh
    simp only [orE,orL,orR,height,hh,← Nat.add_max_add_right,Nat.max_le]
    repeat' apply And.intro
    all_goals
      repeat' apply Nat.succ_le_succ
      first
      | exact fh.trans (by decide)
      | exact lh.trans (by decide)
      | exact rh.trans (by decide)
      | exact vh.trans (by decide)
      | exact max_le (rh.trans (by decide)) (show 0 ≤ 92 by decide)
      | exact max_le (lh.trans (by decide)) (show 0 ≤ 91 by decide)
      | decide

private theorem comparison : Deduction [] P 16 110 := by
  obtain ⟨u,ur,uh⟩ := initial
  obtain ⟨v,vr,vh⟩ := increment
  have ar : Arithmetic P := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  let h := Proof.paInduction (Γ:=[]) P (by simp) ar u v
  refine ⟨Proof.allEHere (p:=P) (h.lift .num),?_,?_⟩
  · erw [rank_allEHere,rank_lift]
    exact max_le ((rank_paInduction _ _ _ _ _).trans
      (max_le (max_le ur vr) (by decide))) (by decide)
  · erw [height_allEHere,height_lift,height_paInduction]
    apply Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (max_le _ _) 1) 1) 1
    · exact Nat.succ_le_succ ((max_le_max (Nat.add_le_add_right vh 2) (Nat.add_le_add_right uh 1)).trans (by decide))
    · decide

private theorem trichotomyVar : Deduction [] (casesAt (number i) (number j)) 16 120 := by
  let a := lt (number i) (succ (number j))
  obtain ⟨x,r,h⟩ := comparison
  obtain ⟨t,s,g⟩ := Calibrate.upTo (Γ:=[a]) i j
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
  refine ⟨x.orE t.orL (Proof.orR (.hyp .here)),?_,?_⟩
  · simp only [orE,orL,orR,rank]
    exact max_le r (max_le (by decide) (max_le (max_le (max_le s (by decide)) (by decide)) (by decide)))
  · simp only [List.length_cons,List.length_nil] at g
    simp only [orE,orL,orR,height]
    exact Nat.succ_le_succ (max_le (h.trans (by decide)) (Nat.succ_le_succ (max_le
      (by decide) (Nat.succ_le_succ (max_le (Nat.succ_le_succ (Nat.succ_le_succ (max_le
        (g.trans (by decide)) (by decide)))) (by decide))))))

theorem trichotomy (x y : Num F) : Deduction Γ
    (((lt x y).disj (.equal y x)).disj (lt y x)) 16 (121+Γ.length) := by
  exact Root.inst (Γ:=Γ) (Root.seq2 x y) trichotomyVar

end

section
open Root (Num lt)
open private Root.Eqn Root.sym from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Equality.liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeGroundEquality
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll

private theorem literal (i j : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (h : Ref Γ (lt (number i) (number j))) :
    Deduction Γ (member (name i) (name j)) 16 12 := by
  have law : Deduction Γ ((member (name i) (name j)).iff
      (numeralMembers (name i) (number j))) 7 2 :=
    ((Deduction.hyp N).allEBound (name i)).allEBound (number j)
  have eq : Deduction Γ (.equal (name i) (name i)) 0 0 := ⟨.eqRefl _,le_rfl,le_rfl⟩
  have hit : Deduction Γ (numeralMembers (name i) (number j)) 4 3 :=
    Deduction.exIBound (k:=4) _ (number i) (eq.andI (Deduction.hyp h))
  exact (law.backward.mp hit).enlarge (by change 7 ≤ 16; decide) (by decide)

private theorem strict (i j : Variable F Kind.num) (N : Ref Γ (numeralLaw F))
    (p : CodeInduction.Quot.Compose.Pairs Γ 148)
    (small : F.length ≤ 96) (short : Γ.length ≤ 96)
    (laws : Equality.Laws Γ 16000 14220)
    (reg : Deduction Γ (Line.read noSelf Fin.elim0) 16000 14220)
    (a : Ref Γ (guard (name i))) (b : Ref Γ (guard (name j)))
    (eq : Deduction Γ (nameEquality (name i) (name j)) 16000 14221)
    (less : Ref Γ (lt (number i) (number j))) :
    Deduction Γ .falsum 16000 16032 := by
  have h := Positive.NumeralSet.quotient p small short (literal i j N less)
  have g : Deduction Γ (guard (name i)) 16000 14220 :=
    (Deduction.hyp a).enlarge (by decide) (by decide)
  have k : Deduction Γ (guard (name j)) 16000 14220 :=
    (Deduction.hyp b).enlarge (by decide) (by decide)
  have rev := (laws.reverse g k).mp eq
  have self := (((laws.changeMember g g k g).mp (laws.identity g)).mp rev).mp h
  have v := Line.CheckChild.applyAll (by decide) reg g
  rw [Line.read_ambient] at v
  change Deduction Γ ((quotientMember (name i) (name i)).imp .falsum) _ _ at v
  exact (v.mp self).enlarge (by decide) (by decide)

def reflects (x y : Num F) :=
  (Guards.I x).imp ((Guards.I y).imp ((nameEquality (nu x) (nu y)).imp (.equal x y)))

def statement (F : Ctx) : Form F :=
  ((reflects (number (F:=.num :: .num :: F) (.there .here))
    (number .here)).forallFreeTop Kind.num).forallFreeTop Kind.num

private abbrev Scope := Kind.num :: Kind.num :: base
private abbrev a : Variable Scope Kind.num := .there .here
private abbrev b : Variable Scope Kind.num := .here

private abbrev openNames :=
  nameEquality (name a) (name b) :: guard (name b) :: guard (name a) ::
    liftHyps .num (liftHyps .num start)

private theorem unequalCases : Deduction openNames (.equal (number a) (number b)) 16000 16048 := by
  let x := number a
  let y := number b
  let le := (lt x y).disj (.equal y x)
  let left := le :: openNames
  let ltCase := lt x y :: left
  let gtCase := lt y x :: openNames
  have ps : CodeInduction.Quot.Compose.Pairs openNames 131 :=
    ((((CodeInduction.Quot.Compose.liftPairs .num
      (CodeInduction.Quot.Compose.liftPairs .num Positive.NumeralSet.pairsStart)).weaken _).weaken _).weaken _)
  have reg : Deduction openNames (Line.read noSelf Fin.elim0) 16000 14205 :=
    (((Equality.liftClosed .num (Equality.liftClosed .num irreflexive)).weaken _).weaken _).weaken _
  have laws : Equality.Laws openNames 16000 14155 :=
    (((((Equality.startLaws.lift .num).lift .num).weaken _).weaken _).weaken _)
  have n : Ref openNames (numeralLaw Scope) :=
    .there (.there (.there (Numeric.shift .num (Numeric.shift .num Link.Accept.law))))
  have same : Deduction openNames (nameEquality (name a) (name b)) 16000 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have rev := (laws.reverse (x:=name a) (y:=name b)
    ((Deduction.hyp (.there (.there .here))).enlarge (by decide) (by decide))
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))).mp same
  have l := strict (Γ:=ltCase) a b (.there (.there n))
    (((ps.weaken _).weaken _).enlarge le_rfl (by decide)) (by decide) (by decide +kernel)
    (((laws.weaken _).weaken _).enlarge le_rfl (by decide))
    (((reg.weaken _).weaken _).enlarge le_rfl (by decide))
    (.there (.there (.there (.there .here)))) (.there (.there (.there .here)))
    (((same.weaken _).weaken _).enlarge le_rfl (by decide)) .here
  have g := strict (Γ:=gtCase) b a (.there n)
    ((ps.weaken _).enlarge le_rfl (by decide)) (by decide) (by decide +kernel)
    ((laws.weaken _).enlarge le_rfl (by decide)) ((reg.weaken _).enlarge le_rfl (by decide))
    (.there (.there .here)) (.there (.there (.there .here)))
    ((rev.weaken _).enlarge (by decide) (by decide)) .here
  have ok : Root.Eqn (.equal y x :: left) x y 2 :=
    Root.sym ((Deduction.hyp .here).enlarge (by decide) le_rfl :
      Root.Eqn (.equal y x :: left) y x 0)
  obtain ⟨u,ur,uh⟩ := l
  obtain ⟨v,vr,vh⟩ := g
  obtain ⟨w,wr,wh⟩ := ok
  have t : Deduction openNames (le.disj (lt y x)) 16 160 := by
    apply (trichotomy x y).enlarge le_rfl
    decide +kernel
  obtain ⟨q,qr,qh⟩ := t
  let r : Proof left le := .hyp .here
  refine ⟨q.orE (r.orE u.falseE w) v.falseE,?_,?_⟩
  · simp only [orE,falseE,rank,r,le,lt,formulaRank,sortRank,← Nat.add_max_add_right,Nat.max_le]
    repeat' apply And.intro
    all_goals
      first
      | exact ur
      | exact vr
      | exact wr.trans (by decide)
      | exact qr.trans (by decide)
      | exact max_le vr (by decide)
      | exact max_le (by decide) (max_le (max_le (wr.trans (by decide)) (by decide))
          (max_le (max_le (max_le ur (by decide)) (by decide)) (by decide)))
      | decide
  · have rh : r.height = 0 := rfl
    simp only [orE,falseE,height,rh,← Nat.add_max_add_right,Nat.max_le]
    omega

theorem atStart : Deduction start (statement base) 16000 16056 := by
  have h := unequalCases
  unfold openNames at h
  apply h.intro.intro.intro.allI.allI.enlarge _ (by decide)
  have e := Link.Accept.Rep.erank (name a) (name b)
  simp only [formulaRank,formulaRank_all,rank_guard,← Nat.add_max_add_right,Nat.max_le]
  omega

variable {G : Ctx} {s : Kind}

private theorem abstractNum (x : Expr F s) :
    (x.weakenFree Kind.num).substituteMapped (VariableSubstitution.abstractBound (σ:=language) Kind.num)
      VariableSubstitution.abstractFreeTop = x.weakenBound Kind.num := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenFree Kind.num).substituteMapped (VariableSubstitution.abstractBound (σ:=language) Kind.num)
      VariableSubstitution.abstractFreeTop = a.weakenBound Kind.num) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

theorem substAll (p : Form (.num :: F)) (σ : Actual F G) :
    inst (p.forallFreeTop Kind.num) σ =
      (inst p (VariableSubstitution.liftFree Kind.num σ)).forallFreeTop Kind.num := by
  simp only [inst,Formula.substituteFree,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Substitution.free_map,Formula.substituteMapped]
  rw [Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext i v
  cases v with
  | here => rfl
  | there v => exact (abstractNum (σ v)).symm

private theorem substReflects (x y : Num F) (σ : Actual F G) :
    inst (reflects x y) σ = reflects (x.substituteMapped VariableSubstitution.boundId σ)
      (y.substituteMapped VariableSubstitution.boundId σ) :=
  congrArg₂ Formula.imp (subst_guard (nu x) σ)
    (congrArg₂ Formula.imp (subst_guard (nu y) σ)
      (congrArg₂ Formula.imp (subst_nameEquality (nu x) (nu y) σ) rfl))

theorem stable (σ : Actual F G) : inst (statement F) σ = statement G := by
  unfold statement
  rw [substAll,substAll,substReflects]
  rfl

theorem carry (i : Kind) (h : Deduction Γ (statement F) k d) :
    Deduction (liftHyps i Γ) (statement _) k (d+1) := by
  have z := h.lift i
  rw [show (statement F).weakenFree i =
      inst (statement F) (VariableSubstitution.of_renaming (VariableRenaming.weaken i)) from
      (Formula.substituteMapped_of_renaming _ _).symm,stable] at z
  exact z

private theorem erase (x y : Num F) :
    (x.weakenFree Kind.num).substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.instantiateFreeTop y) = x := by
  simp only [Term.weakenFree,Renaming.weakenFree,Renaming.free,Term.rename]
  rw [← Term.substituteMapped_of_renaming,Term.substituteMapped_comp]
  exact Term.substituteMapped_id x

private theorem price (x y : Num F) : formulaRank (reflects x y) ≤ 64 := by
  have e := Link.Accept.Rep.erank (nu x) (nu y)
  simp only [reflects,Guards.rankI,formulaRank,← Nat.add_max_add_right,Nat.max_le]
  omega

theorem applyAt (h : Deduction Γ (statement F) k d) (room : 256 ≤ k) (x y : Num F) :
    Deduction Γ (reflects x y) k (d+2) := by
  let u := reflects (number (F:=.num :: .num :: F) (.there .here)) (number .here)
  let t := reflects (x.weakenFree Kind.num) (number .here)
  have a : Deduction Γ (t.forallFreeTop Kind.num) k (d+1) := by
    have e : inst (u.forallFreeTop Kind.num) (VariableSubstitution.instantiateFreeTop x) =
        t.forallFreeTop Kind.num := by
      unfold u
      rw [substAll,substReflects]
      rfl
    rw [← e]
    unfold statement at h
    apply (h.allE x).enlarge _ le_rfl
    have m := price (number (F:=.num :: .num :: F) (.there .here)) (number .here)
    rw [formulaRank_all]
    omega
  have e : inst t (VariableSubstitution.instantiateFreeTop y) = reflects x y := by
    unfold t
    rw [substReflects,erase]
    rfl
  rw [← e]
  apply (a.allE y).enlarge _ le_rfl
  have r : formulaRank t ≤ 64 := price _ _
  omega

end
end Q5Bounds.Frontend.SetProof.GroundMatrix.Reflection
end

/-! # Equality using a shared output of two arithmetic term graphs -/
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
open MatrixEval (Arg shift)
open SetArithmetic (Slots three)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Gen.wk Line.Gen.wkGuard Line.Gen.wkTerm from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private Line.CheckChild.consume from Q5Bounds.Q5.Lower.Frontend.CodeCheckChild
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open Proof
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}

theorem Extension.reflect (h : Extension Γ d) : Deduction Γ (Reflection.statement F) budget d := by
  induction h with
  | initial => exact Reflection.atStart.enlarge (by decide) (by decide)
  | lift _ i ih => exact Reflection.carry i ih
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

theorem Match.weaken (m : Match Γ s w σ d) (p : Form F) :
    Match (p::Γ) s w σ (d+1) :=
  ⟨m.context.weaken p,fun i => (m.hereditary i).weaken p,fun i => (m.numerical i).weaken p,
    fun i => (m.equal i).weaken p⟩

theorem Match.raise (m : Match Γ s w σ d) (r : d ≤ e) : Match Γ s w σ e :=
  ⟨m.context.raise r,fun i => (m.hereditary i).enlarge le_rfl r,
    fun i => (m.numerical i).enlarge le_rfl r,fun i => (m.equal i).enlarge le_rfl r⟩

def raised (k : Kind) (σ : Sub B F) : Sub B (k::F) := fun i => (σ i).weakenFree k

theorem Match.lift (m : Match Γ s w σ d) (k : Kind) :
    Match (liftHyps k Γ) s (fun i => (w i).weakenFree k) (raised k σ) (d+1) := by
  refine ⟨m.context.lift k,?_,?_,?_⟩
  · intro i
    rw [← Line.Gen.wkGuard]
    exact (m.hereditary i).lift k
  · intro i
    have h := (m.numerical i).lift k
    unfold Guards.I at h
    rw [Line.Gen.wkGuard] at h
    exact h
  · intro i
    have h := (m.equal i).lift k
    rw [Line.Gen.wk,subst_nameEquality] at h
    exact (congrArg₂ nameEquality (Line.Gen.wkTerm k (w (s.bound i)))
      (Line.Gen.wkTerm k (nu (atVar σ i)))) ▸ h

theorem numericLift (k : Kind) (σ : Sub B F) (p : FormB B) :
    (numeric σ p).weakenFree k = numeric (raised k σ) p := by
  rw [Line.Gen.wk]
  simp only [numeric,CodeReadout.plug,inst,Formula.substituteFree,Substitution.free_map,
    Formula.substitute,Formula.substituteMapped_comp]
  congr 1
  · funext s i
    exact Term.substituteMapped_of_renaming (VariableRenaming.weaken k) (σ i)
  · funext s i
    cases i

abbrev graph (s : Slots B [] n) (t : Arg B) := SetArithmetic.graph S s.up 0 t

def TermAgreement (t : Arg B) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d n : Nat} {s : Slots B [] n}
    {w : Fin n → Raw F} {σ : Sub B F} {u : Raw F},
    Match Γ s w σ d → 1024 + 4 * depth (graph s t) ≤ budget →
    Deduction Γ (guard u) budget d →
    Compare Γ (Line.read (graph s t) (Fin.cases u w)) (nameEquality u (nu (value σ t)))
      budget (d+16*depth (graph s t)+8192)

variable {a b : Arg B}

private theorem amount (s : Slots B [] n) (a b : Arg B) :
    size s (.equal a b) = max (depth (graph s a)) (depth (graph s b)+1) + 5 := by
  rw [size,SetArithmetic.formula]
  change depth (ex (andF _ _)) = _
  rw [depth_ex,depth_and]

private theorem atOutput (s : Slots B [] n) (w : Fin n → Raw F) (a b : Arg B) :
    raw s w (.equal a b) = Link.quantified (Link.both
      (Line.read (graph s a) (Line.CheckChild.push w))
      (Line.read (graph s b) (Line.CheckChild.push w))) := by
  rw [raw,SetArithmetic.formula]
  change (Line.read (.all (.imp (andF (graph s a) (graph s b)) .bot)) w).imp .falsum = _
  rw [Line.Ground.readAll]
  rfl

private theorem extracted (m : Match Γ s w σ d)
    (h : Small s (.equal a b)) (t : TermAgreement a) (v : TermAgreement b)
    {u : Raw F} (g : Deduction Γ (guard u) budget d)
    (x : Deduction Γ (Line.read (graph s a) (Fin.cases u w)) budget 0)
    (y : Deduction Γ (Line.read (graph s b) (Fin.cases u w)) budget 0) :
    Deduction Γ (numeric σ (.equal a b)) budget (d + charge s (.equal a b) - 64) := by
  unfold Small at h
  have l := amount s a b
  let e := d + 16 * size s (.equal a b) + 8192
  have de : d ≤ e := by unfold e; omega
  have la : 1024 + 4 * depth (graph s a) ≤ budget := by omega
  have lb : 1024 + 4 * depth (graph s b) ≤ budget := by omega
  have ca := t m la g
  have cb := v m lb g
  have i := (ca.read.mp x).enlarge (max_le le_rfl le_rfl) (show _ ≤ e by unfold e; omega)
  have j := (cb.read.mp y).enlarge (max_le le_rfl le_rfl) (show _ ≤ e by unfold e; omega)
  have p := (m.guards.term s.up 0 a).enlarge le_rfl (show _ ≤ e by unfold graph at l; unfold e; omega)
  have q := (m.guards.term s.up 0 b).enlarge le_rfl (show _ ≤ e by unfold graph at l; unfold e; omega)
  have r := (m.context.raise de).equality
  have flip := (r.reverse (g.enlarge le_rfl de) p).mp i
  have eq := ((r.chain p (g.enlarge le_rfl de) q).mp flip).mp j
  have read := Reflection.applyAt m.context.reflect (by decide) (value σ a) (value σ b)
  change Deduction _ (.equal (value σ a) (value σ b)) _ _
  apply (((read.mp p).mp q).mp eq).enlarge
  · simp
  · unfold e charge
    omega

private theorem readEquality (m : Match Γ s w σ d)
    (h : Small s (.equal a b)) (t : TermAgreement a) (v : TermAgreement b) :
    Deduction Γ ((raw s w (.equal a b)).imp (numeric σ (.equal a b)))
      budget (d + charge s (.equal a b)) := by
  let p := raw s w (.equal a b)
  let q := numeric σ (.equal a b)
  have hp : formulaRank p + 32 ≤ budget := h.left w
  have hq : formulaRank q + 32 ≤ budget := h.right σ
  let A := Line.read (graph s a) (Line.CheckChild.push w)
  let C := Line.read (graph s b) (Line.CheckChild.push w)
  have next := ((((m.weaken p).lift .raw).weaken (guard top)).weaken A).weaken C
  have g := extracted (a:=a) (b:=b) (u:=top) next h t v
    (Line.CheckChild.assume (.there (.there .here)))
    (Line.CheckChild.assume (.there .here)) (Line.CheckChild.assume .here)
  have step : Deduction (p :: Γ) p budget 0 := Line.CheckChild.assume .here
  have form : p = Link.quantified (Link.both A C) := atOutput s w a b
  have step' : Deduction (p :: Γ) (Link.quantified (Link.both A C)) budget 0 :=
    Eq.mp (congrArg (fun u => Deduction (p::Γ) u budget 0) form) step
  have u := Line.CheckChild.consume (q:=q) (by rw [← form]; omega) (by omega)
    step' (by unfold q; rw [numericLift]; exact g)
  change Deduction Γ (p.imp q) _ _
  apply u.intro.enlarge
  · simp only [formulaRank]; omega
  · unfold charge
    omega

private theorem native (x y : Root.Num F) (e : Ref Γ (.equal x y))
    (z : Deduction Γ (nameEquality (nu x) (nu x)) budget (d+2)) :
    Deduction Γ (nameEquality (nu x) (nu y)) budget (d+4) := by
  let p : Form (.num :: F) := nameEquality ((nu x).weakenFree Kind.num) (name .here)
  have atTerm (t : Root.Num F) : p.instantiateFreeTop t = nameEquality (nu x) (nu t) := by
    change inst p (VariableSubstitution.instantiateFreeTop t) = _
    unfold p
    rw [subst_nameEquality]
    have r : ((nu x).weakenFree Kind.num).substituteMapped VariableSubstitution.boundId
        (VariableSubstitution.instantiateFreeTop t) = nu x := by
      simp only [Term.weakenFree,Renaming.weakenFree,Renaming.free,Term.rename]
      rw [← Term.substituteMapped_of_renaming,Term.substituteMapped_comp]
      exact Term.substituteMapped_id _
    rw [r]
    rfl
  rw [← atTerm y]
  rw [← atTerm x] at z
  obtain ⟨f,fr,fh⟩ := z
  let g : Proof Γ (.equal x y) := .hyp e
  refine ⟨g.eqSubst p f,?_,?_⟩
  · rw [rank_eqSubst]
    have a : formulaRank p ≤ 18 := Link.Accept.Rep.erank _ _
    have b : g.rank = 0 := rfl
    unfold budget at *
    omega
  · rw [height_eqSubst]
    have b : g.height = 0 := rfl
    omega

private theorem build (m : Match Γ s w σ d)
    (h : Small s (.equal a b)) (t : TermAgreement a) (v : TermAgreement b)
    (e : Ref Γ (.equal (value σ a) (value σ b)))
    (ga : Deduction Γ (Guards.I (value σ a)) budget d) :
    Deduction Γ (raw s w (.equal a b)) budget (d+16*size s (.equal a b)+8204) := by
  unfold Small at h
  have l := amount s a b
  have p := m.context.equality.identity ga
  have q := native _ _ e p
  have x := (t m (by omega) ga).write.mp p
  have y := (v m (by omega) ga).write.mp q
  have z := Line.CheckChild.pairI (p:=graph s a) (q:=graph s b)
    (ρ:=Fin.cases (nu (value σ a)) w) (k:=budget)
    (by rw [depth_and]; omega)
    (x.enlarge (max_le le_rfl le_rfl) le_rfl) (y.enlarge (max_le le_rfl le_rfl) le_rfl)
  rw [raw,SetArithmetic.formula]
  apply (Line.CheckChild.exI (p:=andF (graph s a) (graph s b)) (ρ:=w)
    (by rw [depth_ex,depth_and]; omega) ga z).enlarge le_rfl
  omega

private theorem writeEquality (m : Match Γ s w σ d)
    (h : Small s (.equal a b)) (t : TermAgreement a) (v : TermAgreement b) :
    Deduction Γ ((numeric σ (.equal a b)).imp (raw s w (.equal a b)))
      budget (d + charge s (.equal a b)) := by
  let p := numeric σ (.equal a b)
  let q := Guards.I (value σ a)
  have first : Deduction (p :: Γ) q budget (d + 1 + depth (graph s a)) :=
    (m.weaken p).guards.term s.up 0 a
  have next := build (a:=a) (b:=b) ((m.weaken p).weaken q) h t v
    (.there .here) (Line.CheckChild.assume .here)
  have hp : formulaRank p + 32 ≤ budget := h.right σ
  have hq : formulaRank q = 11 := Guards.rankI _
  have hr := h.left w
  change Deduction Γ (p.imp _) _ _
  apply (first.cut next).intro.enlarge
  · simp only [formulaRank]; omega
  · have l := amount s a b
    unfold charge
    omega

theorem equality (t : TermAgreement a) (v : TermAgreement b) : Agreement (.equal a b) := by
  intro F Γ d n s w σ m h
  exact ⟨h.left w,h.right σ,readEquality m h t v,writeEquality m h t v⟩

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
