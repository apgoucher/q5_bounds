import Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
import Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic

/-! # Active children of check names

Follow the entry supplied by `Certificate.activeF` to the pair that belongs
to the parent. The first clause in the parent's recursion graph justifies
this pair by a predecessor and a graph entry. `replaceF` identifies the
first coordinate. Reusing the same graph then certifies the child.

The argument works for every input set, including ω. Only the parent,
its input and the child need explicit guards. Each existential supplies
the guard for its own witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.CheckChild
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Ground (old)
open Q5Bounds.Choice.SetForcing
open RawAccessibleNames (guard)
open VonNeumannArithmetic (ordered entry ex andF empty)
open SetArithmetic (two three rename)
open GraphKit (depth)

open ForcedFinish.Link (both quantified)
open private Ground.shiftRead from Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
open private Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Ground.specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic

variable {F : Ctx} {Γ : Assumptions F} {n r d e k : Nat}

def under (Γ : Assumptions F) (a b : Form (.raw :: F)) :=
  b :: a :: guard top :: liftHyps .raw Γ

def push (ρ : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (old ∘ ρ)

/-! ## Guarded existential rules for the ambient reading -/

theorem carry {p : HF.Formula n} {ρ : Fin n → Raw F} {a b : Form (.raw :: F)}
    (h : Deduction Γ (read p ρ) k d) :
    Deduction (under Γ a b) (read p (old ∘ ρ)) k (d+4) := by
  rw [← Ground.shiftRead]
  exact (((h.lift .raw).weaken _).weaken _).weaken _

theorem carryGuard {x : Raw F} {a b : Form (.raw :: F)}
    (h : Deduction Γ (guard x) k d) :
    Deduction (under Γ a b) (guard (old x)) k (d+4) := by
  rw [old,← Gen.wkGuard]
  exact (((h.lift .raw).weaken _).weaken _).weaken _

theorem assume {p : Form F} (i : Ref Γ p) : Deduction Γ p k d :=
  (Deduction.hyp i).enlarge (Nat.zero_le _) (Nat.zero_le _)

open private ForcedFinish.Link.oppose from Q5Bounds.Q5.Lower.Frontend.CodeLinkBind

private theorem byContra {q : Form F} (rq : formulaRank q + 16 ≤ k)
    (d₀ : Deduction (q.neg :: Γ) .falsum k d) : Deduction Γ q k (d+3) := by
  obtain ⟨u,ur,uh⟩ := d₀
  refine ⟨.byContradiction u,?_,?_⟩
  · simp only [Proof.byContradiction,Proof.falseE,Proof.rank,formulaRank]
    omega
  · simp only [Proof.byContradiction,Proof.falseE,Proof.height]
    omega

set_option maxHeartbeats 500000 in
private theorem consume {a b : Form (.raw :: F)} {q : Form F}
    (rp : formulaRank (quantified (both a b)) + 16 ≤ k)
    (rq : formulaRank q + 16 ≤ k)
    (h : Deduction Γ (quantified (both a b)) k d)
    (body : Deduction (under Γ a b) (q.weakenFree Kind.raw) k e) :
    Deduction Γ q k (max d e + 24) := by
  let Δ := q.neg :: Γ
  let Θ := under Δ a b
  simp only [quantified,both,Proof.formulaRank_all,formulaRank] at rp
  have w : Deduction Θ (q.weakenFree Kind.raw) k (e+10) := by
    have j := (((body.intro.intro.intro.weaken (q.neg.weakenFree Kind.raw)).weaken
      (guard top)).weaken a).weaken b
    apply (((j.mp (Deduction.hyp (.there (.there .here)))).mp
      (Deduction.hyp (.there .here))).mp (Deduction.hyp .here)).enlarge
    · simp only [Proof.formulaRank_weaken,formulaRank]
      omega
    · omega
  have v : Deduction Θ .falsum k (e+12) := by
    apply (ForcedFinish.Link.oppose w (.there (.there (.there .here)))).enlarge
    · rw [Proof.formulaRank_weaken]; omega
    · omega
  have z : Deduction (guard top :: liftHyps .raw Δ) (a.imp (b.imp .falsum)) k (e+14) := by
    apply v.intro.intro.enlarge _ le_rfl
    simp only [formulaRank]
    omega
  have t : Deduction (both a b :: guard top :: liftHyps .raw Δ) .falsum k (e+16) :=
    ((Deduction.hyp .here).mp (z.weaken _)).enlarge (max_le le_rfl (Nat.zero_le _)) (by omega)
  have all : Deduction Δ (((guard top).imp ((both a b).imp .falsum)).forallFreeTop Kind.raw)
      k (e+19) := by
    apply t.intro.intro.allI.enlarge _ le_rfl
    simp only [both,formulaRank]
    omega
  refine (byContra (d:=max d e + 21) rq ?_).enlarge le_rfl le_rfl
  exact ((h.weaken _).mp all).enlarge (max_le le_rfl le_rfl) (by omega)

theorem usePair {p q : HF.Formula (n+1)} {ρ : Fin n → Raw F}
    {u : HF.Formula r} {σ : Fin r → Raw F}
    (rp : 34 + 4 * depth (ex (andF p q)) ≤ k)
    (ru : 34 + 4 * depth u ≤ k)
    (h : Deduction Γ (read (ex (andF p q)) ρ) k d)
    (body : Deduction (under Γ (read p (push ρ)) (read q (push ρ)))
      (read u (old ∘ σ)) k e) :
    Deduction Γ (read u σ) k (max d e + 24) := by
  have shape : read (ex (andF p q)) ρ =
      quantified (both (read p (push ρ)) (read q (push ρ))) := by
    change (read (.all (.imp (andF p q) .bot)) ρ).imp .falsum = _
    rw [Ground.readAll]
    rfl
  rw [shape] at h
  rw [← Ground.shiftRead] at body
  refine consume ?_ ?_ h body
  · rw [← shape]
    have := read_rank (ex (andF p q)) ρ
    omega
  · have := read_rank u σ
    omega

theorem project {p q : HF.Formula n} {ρ : Fin n → Raw F}
    (room : 34 + 4 * depth (andF p q) ≤ k)
    (h : Deduction Γ (read (andF p q) ρ) k d) :
    Deduction Γ (read p ρ) k (d+8) ∧ Deduction Γ (read q ρ) k (d+8) := by
  apply ForcedFinish.Link.Convert.get _ h
  change formulaRank (read (andF p q) ρ) + 16 ≤ k
  have := read_rank (andF p q) ρ
  omega

theorem applyAll {p : HF.Formula (n+1)} {ρ : Fin n → Raw F} {x : Raw F}
    (room : 34 + 4 * depth (.all p) ≤ k)
    (h : Deduction Γ (read (.all p) ρ) k d)
    (g : Deduction Γ (guard x) k e) :
    Deduction Γ (read p (Fin.cases x ρ)) k (max d e + 2) := by
  have := read_rank (.all p) ρ
  exact (Ground.specialiseAt p ρ x (h.enlarge le_rfl (le_max_left ..))
    (g.enlarge le_rfl (le_max_right ..))).enlarge (by omega) le_rfl

theorem pairI {p q : HF.Formula n} {ρ : Fin n → Raw F}
    (room : 34 + 4 * depth (andF p q) ≤ k)
    (a : Deduction Γ (read p ρ) k d) (b : Deduction Γ (read q ρ) k e) :
    Deduction Γ (read (andF p q) ρ) k (max d e + 4) := by
  let x := (read p ρ).imp ((read q ρ).imp .falsum)
  have v : Deduction (x :: Γ) x 0 0 := .hyp .here
  apply (((v.mp (a.weaken _)).mp (b.weaken _)).intro).enlarge
  · change max _ (formulaRank (read (andF p q) ρ)) ≤ k
    have := read_rank (andF p q) ρ
    omega
  · omega

theorem exI {p : HF.Formula (n+1)} {ρ : Fin n → Raw F} {x : Raw F}
    (room : 34 + 4 * depth (ex p) ≤ k)
    (g : Deduction Γ (guard x) k d) (h : Deduction Γ (read p (Fin.cases x ρ)) k e) :
    Deduction Γ (read (ex p) ρ) k (max d e + 5) := by
  have v : Deduction (read (.all (.imp p .bot)) ρ :: Γ)
      (read (.all (.imp p .bot)) ρ) k 0 := assume .here
  have z := applyAll (by change 34 + 4 * depth (.imp (.all (.imp p .bot)) .bot) ≤ k at room
                         rw [depth] at room
                         omega) v (g.weaken _)
  change Deduction _ ((read p (Fin.cases x ρ)).imp .falsum) _ _ at z
  apply ((z.mp (h.weaken _)).intro).enlarge
  · change max _ (formulaRank (read (ex p) ρ)) ≤ k
    have := read_rank (ex p) ρ
    omega
  · omega

open private read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-! ## Identifying the child in the pair that appears in the check name

The pure set law below is sufficient. No properties of the order or of
the empty tag enter the identification of the first coordinate. -/

/-- With a common Kuratowski pair, either first coordinate may serve
as the output of the same graph entry. -/
def replaceF : HF.Formula 0 :=
  .all (.all (.all (.all (.all (.all (.all
    (.imp (ordered 6 5 4) (.imp (ordered 3 2 4) (.imp (entry 1 0 3) (entry 1 0 6))))))))))

/-- The two slots are the ground input and the child name. -/
def childF : HF.Formula 2 :=
  ex (andF (.mem 0 1) (rename (three 2 0 0) GraphKit.Checks.formula))

theorem atOrder (x y z : Fin n) (ρ : Fin n → Raw F) :
    read (ordered x y z) ρ = read (ordered 0 1 2) (three (ρ x) (ρ y) (ρ z)) := by
  rw [show ordered x y z = rename (three x y z) (ordered 0 1 2) from rfl,
    read_rename,SetArithmetic.three_map]

theorem atEntry (g i x : Fin n) (ρ : Fin n → Raw F) :
    read (entry g i x) ρ = read (entry 0 1 2) (three (ρ g) (ρ i) (ρ x)) := by
  rw [show entry g i x = rename (three g i x) (entry 0 1 2) from rfl,
    read_rename,SetArithmetic.three_map]

theorem atMem (x y : Fin n) (ρ : Fin n → Raw F) :
    read (.mem x y) ρ = read (.mem 0 1) (two (ρ x) (ρ y)) := by
  rw [show HF.Formula.mem x y = rename (two x y) (.mem 0 1) from rfl,
    read_rename,SetArithmetic.two_map]

theorem carryThree {p : HF.Formula 3} {x y z : Raw F} {a b : Form (.raw :: F)}
    (h : Deduction Γ (read p (three x y z)) k d) :
    Deduction (under Γ a b) (read p (three (old x) (old y) (old z))) k (d+4) := by
  rw [← SetArithmetic.three_map]
  exact carry h

theorem carryLaw {a b : Form (.raw :: F)}
    (h : Deduction Γ (read replaceF Fin.elim0) k d) :
    Deduction (under Γ a b) (read replaceF Fin.elim0) k (d+4) := by
  have t := carry (a:=a) (b:=b) h
  rwa [show old ∘ (Fin.elim0 : Fin 0 → Raw F) = Fin.elim0 from funext (fun i => Fin.elim0 i)] at t

theorem hit {p q : Form F} (a : Deduction Γ (p.imp q) k d)
    (b : Deduction Γ p k e) : Deduction Γ q k (max d e + 1) :=
  (a.mp b).enlarge (max_le le_rfl le_rfl) (by omega)

private theorem last (ρ : Fin 7 → Raw F) :
    read (.imp (ordered 6 5 4) (.imp (ordered 3 2 4) (.imp (entry 1 0 3) (entry 1 0 6)))) ρ =
      (read (ordered 0 1 2) (three (ρ 6) (ρ 5) (ρ 4))).imp
      ((read (ordered 0 1 2) (three (ρ 3) (ρ 2) (ρ 4))).imp
      ((read (entry 0 1 2) (three (ρ 1) (ρ 0) (ρ 3))).imp
        (read (entry 0 1 2) (three (ρ 1) (ρ 0) (ρ 6))))) := by
  rw [read_imp,read_imp,read_imp,atOrder 6,atOrder 3,atEntry 1 0 3,atEntry 1 0 6]

theorem replaceEntry {x y z a b g i : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (X : Deduction Γ (guard x) k d) (Y : Deduction Γ (guard y) k d)
    (Z : Deduction Γ (guard z) k d) (A : Deduction Γ (guard a) k d)
    (B : Deduction Γ (guard b) k d) (G : Deduction Γ (guard g) k d)
    (I : Deduction Γ (guard i) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three x y z)) k d)
    (r : Deduction Γ (read (ordered 0 1 2) (three a b z)) k d)
    (h : Deduction Γ (read (entry 0 1 2) (three g i a)) k d) :
    Deduction Γ (read (entry 0 1 2) (three g i x)) k (d+17) := by
  unfold replaceF at law
  have first := applyAll (by apply le_trans _ room; decide +kernel) law X
  have second := applyAll (by apply le_trans _ room; decide +kernel) first Y
  have third := applyAll (by apply le_trans _ room; decide +kernel) second Z
  have fourth := applyAll (by apply le_trans _ room; decide +kernel) third A
  have fifth := applyAll (by apply le_trans _ room; decide +kernel) fourth B
  have sixth := applyAll (by apply le_trans _ room; decide +kernel) fifth G
  have finalStep := applyAll (by apply le_trans _ room; decide +kernel) sixth I
  rw [last] at finalStep
  exact (hit (hit (hit finalStep l) r) h).enlarge le_rfl (by omega)

/-! ## Exposing the local clause of the check-name computation -/

open private Q5Bounds.Theory.StructuralRecursion.goodFormula
  from Q5Bounds.Theory.StructuralRecursion

def op : HF.Formula 2 := ex (andF (empty 0) (ordered 2 0 1))

def goodF : HF.Formula 1 := Q5Bounds.Theory.StructuralRecursion.goodFormula op 0

def graphF : HF.Formula 2 := StructuralRecursion.template op

theorem computation (w x z : Raw F) :
    read GraphKit.Checks.formula (three w x z) = read graphF (two x w) := by
  rw [GraphKit.Checks.formula,GraphKit.computation,read_rename,read_rename,
    SetArithmetic.two_map,SetArithmetic.two_map]
  rfl

theorem atGood (g : Fin n) (ρ : Fin n → Raw F) :
    read (Q5Bounds.Theory.StructuralRecursion.goodFormula op g) ρ = read goodF (fun _ => ρ g) := by
  rw [show Q5Bounds.Theory.StructuralRecursion.goodFormula op g =
    rename (fun _ => g) goodF from rfl,read_rename]
  rfl

theorem finish {x u y g : Raw F}
    (room : 2048 ≤ k)
    (Y : Deduction Γ (guard y) k d) (G : Deduction Γ (guard g) k d)
    (m : Deduction Γ (read (.mem 0 1) (two y x)) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (row : Deduction Γ (read (entry 0 1 2) (three g y u)) k d) :
    Deduction Γ (read childF (two x u)) k (d+18) := by
  have check : Deduction Γ (read GraphKit.Checks.formula (three u y y)) k (d+9) := by
    rw [computation,graphF,StructuralRecursion.template]
    refine (exI (x:=g) (e:=d+4) (by apply le_trans _ room; decide +kernel) G ?_).enlarge le_rfl (by omega)
    refine (pairI (d:=d) (e:=d) (by apply le_trans _ room; decide +kernel) ?_ ?_).enlarge le_rfl (by omega)
    · rw [atGood]; exact ok
    · rw [atEntry]; exact row
  unfold childF
  refine (exI (x:=y) (e:=d+13) (by apply le_trans _ room; decide +kernel) Y ?_).enlarge le_rfl (by omega)
  refine (pairI (d:=d) (e:=d+9) (by apply le_trans _ room; decide +kernel) ?_ ?_).enlarge le_rfl (by omega)
  · rw [atMem]; exact m
  · rw [read_rename,SetArithmetic.three_map]; exact check

/-- The inner two clauses of the justification. The outermost slot is
the current pair, followed by its parent and the computation graph. -/
def valueF : HF.Formula 4 :=
  ex (andF (entry 4 1 0) (rename (two 2 0) op))

def reasonF : HF.Formula 3 :=
  ex (andF (.mem 0 2) valueF)

private def firstF : HF.Formula 3 :=
  .all (.imp (.mem 0 1) (rename (three 0 2 3) reasonF))

private def secondF : HF.Formula 3 :=
  .all (.imp (.mem 0 2) (ex (andF (entry 4 1 0)
    (.all (.imp (rename (two 0 1) op) (.mem 0 3))))))

private theorem good :
    goodF = .all (.all (.imp (entry 2 1 0) (andF firstF secondF))) := rfl

theorem justify {x w t g : Raw F}
    (room : 2048 ≤ k) (X : Deduction Γ (guard x) k d)
    (W : Deduction Γ (guard w) k d) (T : Deduction Γ (guard t) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (row : Deduction Γ (read (entry 0 1 2) (three g x w)) k d)
    (m : Deduction Γ (read (.mem 0 1) (two t w)) k d) :
    Deduction Γ (read reasonF (three t x g)) k (d+16) := by
  rw [good] at ok
  have a := applyAll (by apply le_trans _ room; decide +kernel) ok X
  have b := applyAll (by apply le_trans _ room; decide +kernel) a W
  rw [read_imp,atEntry] at b
  have v := (project (by apply le_trans _ room; decide +kernel) (hit b row)).1
  unfold firstF at v
  have r := applyAll (by apply le_trans _ room; decide +kernel) v T
  rw [read_imp,atMem,read_rename,SetArithmetic.three_map] at r
  exact (hit r m).enlarge le_rfl (by omega)

/-! ## Following an active entry back to a predecessor of the input -/

private theorem readAs {p q : Form F} (eq : p = q) (h : Ref Γ p) :
    Deduction Γ q k d := by
  rw [← eq]
  exact assume h

private theorem childRank : 34 + 4 * depth childF ≤ 2048 := by decide +kernel

private theorem fromTag {x u y g t c a : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (T : Deduction Γ (guard t) k d) (A : Deduction Γ (guard a) k d)
    (Y : Deduction Γ (guard y) k d) (G : Deduction Γ (guard g) k d)
    (m : Deduction Γ (read (.mem 0 1) (two y x)) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three u c t)) k d)
    (row : Deduction Γ (read (entry 0 1 2) (three g y a)) k d)
    (tag : Deduction Γ (read op (two t a)) k d) :
    Deduction Γ (read childF (two x u)) k (d+63) := by
  unfold op at tag
  refine (usePair (e:=d+39) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) tag ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine finish (y:=old y) (g:=old g) (d:=d+21) room
    ((carryGuard Y).enlarge le_rfl (by omega))
    ((carryGuard G).enlarge le_rfl (by omega)) ?_
    ((carry ok).enlarge le_rfl (by omega)) ?_
  · rw [← SetArithmetic.two_map]
    exact (carry m).enlarge le_rfl (by omega)
  · refine replaceEntry (d:=d+4) room (carryLaw law) (carryGuard U) (carryGuard C)
      (carryGuard T) (carryGuard A) (B:=assume (.there (.there .here)))
      (b:=top) (G:=carryGuard G) (I:=carryGuard Y) (l:=carryThree l) (r:=?_)
      (h:=carryThree row)
    exact readAs (atOrder 2 0 1 (push (two t a))) .here

private theorem fromValue {x u y g t c : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (T : Deduction Γ (guard t) k d)
    (Y : Deduction Γ (guard y) k d) (G : Deduction Γ (guard g) k d)
    (m : Deduction Γ (read (.mem 0 1) (two y x)) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three u c t)) k d)
    (val : Deduction Γ (read valueF (Fin.cases y (three t x g))) k d) :
    Deduction Γ (read childF (two x u)) k (d+91) := by
  unfold valueF at val
  refine (usePair (e:=d+67) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) val ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromTag (a:=top) (d:=d+4) room (carryLaw law) (carryGuard U) (carryGuard C)
    (carryGuard T) (assume (.there (.there .here))) (carryGuard Y) (carryGuard G)
    ?_ (carry ok) (carryThree l) ?_ ?_
  · rw [← SetArithmetic.two_map]
    exact carry m
  · exact readAs (atEntry 4 1 0 (push (Fin.cases y (three t x g)))) (.there .here)
  · let ρ := push (Fin.cases y (three t x g))
    exact readAs ((read_rename op (two 2 0) ρ).trans
      (congrArg (read op) (SetArithmetic.two_map ρ 2 0))) .here

private theorem fromReason {x u g t c : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (T : Deduction Γ (guard t) k d) (G : Deduction Γ (guard g) k d)
    (ok : Deduction Γ (read goodF (fun _ => g)) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three u c t)) k d)
    (p : Deduction Γ (read reasonF (three t x g)) k d) :
    Deduction Γ (read childF (two x u)) k (d+119) := by
  unfold reasonF at p
  refine (usePair (e:=d+95) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) p ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromValue (y:=top) (d:=d+4) room (carryLaw law) (carryGuard U) (carryGuard C)
    (carryGuard T) (assume (.there (.there .here))) (carryGuard G) ?_
    (carry ok) (carryThree l) (assume .here)
  exact readAs (atMem 0 2 (push (three t x g))) (.there .here)

private theorem fromPair {x w u t c : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (X : Deduction Γ (guard x) k d) (W : Deduction Γ (guard w) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (T : Deduction Γ (guard t) k d)
    (parent : Deduction Γ (read GraphKit.Checks.formula (three w x x)) k d)
    (l : Deduction Γ (read (ordered 0 1 2) (three u c t)) k d)
    (m : Deduction Γ (read (.mem 0 1) (two t w)) k d) :
    Deduction Γ (read childF (two x u)) k (d+163) := by
  rw [computation,graphF,StructuralRecursion.template] at parent
  refine (usePair (e:=d+139) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) parent ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromReason (g:=top) (d:=d+20) room
    ((carryLaw law).enlarge le_rfl (by omega))
    ((carryGuard U).enlarge le_rfl (by omega)) ((carryGuard C).enlarge le_rfl (by omega))
    ((carryGuard T).enlarge le_rfl (by omega)) (assume (.there (.there .here))) ?_
    ((carryThree l).enlarge le_rfl (by omega)) ?_
  · exact readAs (atGood 0 (push (two x w))) (.there .here)
  · refine justify (d:=d+4) room (carryGuard X) (carryGuard W) (carryGuard T) ?_ ?_ ?_
    · exact readAs (atGood 0 (push (two x w))) (.there .here)
    · exact readAs (atEntry 0 1 2 (push (two x w))) .here
    · rw [← SetArithmetic.two_map]
      exact carry m

private theorem fromEntry {x w u c : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (X : Deduction Γ (guard x) k d) (W : Deduction Γ (guard w) k d)
    (U : Deduction Γ (guard u) k d) (C : Deduction Γ (guard c) k d)
    (parent : Deduction Γ (read GraphKit.Checks.formula (three w x x)) k d)
    (row : Deduction Γ (read (entry 0 1 2) (three w u c)) k d) :
    Deduction Γ (read childF (two x u)) k (d+191) := by
  unfold entry at row
  refine (usePair (e:=d+167) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) row ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromPair (t:=top) (d:=d+4) room (carryLaw law) (carryGuard X) (carryGuard W)
    (carryGuard U) (carryGuard C) (assume (.there (.there .here))) (carryThree parent) ?_ ?_
  · exact readAs (atOrder 2 3 0 (push (three w u c))) (.there .here)
  · exact readAs (atMem 0 1 (push (three w u c))) .here

/-- A child active in a check name is itself a check name of a member
of the input. The same recursion graph certifies both values. -/
theorem extract {v w u s c D : Raw F}
    (room : 2048 ≤ k) (law : Deduction Γ (read replaceF Fin.elim0) k d)
    (hv : Deduction Γ (guard v) k d) (hw : Deduction Γ (guard w) k d)
    (hu : Deduction Γ (guard u) k d)
    (parent : Deduction Γ (read GraphKit.Checks.formula (three w v v)) k d)
    (act : Deduction Γ (read (Certificate.activeF 0 1 2 3 4) (Atomic.five s u w c D)) k d) :
    Deduction Γ (read childF (two v u)) k (d+256) := by
  unfold Certificate.activeF at act
  refine (usePair (e:=d+195) (by apply le_trans _ room; decide +kernel)
    (childRank.trans room) act ?_).enlarge le_rfl (by omega)
  rw [SetArithmetic.two_map]
  refine fromEntry (c:=top) (d:=d+4) room (carryLaw law) (carryGuard hv) (carryGuard hw)
    (carryGuard hu) (assume (.there (.there .here))) (carryThree parent) ?_
  exact readAs (atEntry 3 2 0 (push (Atomic.five s u w c D))) (.there .here)

end Q5Bounds.Frontend.CodeInduction.Line.CheckChild
end
