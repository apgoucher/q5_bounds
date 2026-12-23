import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildValid
import Q5Bounds.Q5.Lower.Frontend.CodeNameLevel
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

/-! # The name domain at the actual last height of the retained graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

/-- Only the closed one-parameter Separation instance for eligibility is needed. -/
def domainLaw := PathSeparate.sepF NameTests.eligible

theorem domainBackground (h : Background Ω) : Background (closedAtInput domainLaw :: Ω) :=
  h.consClosed (PathSeparate.sepAtSetup NameTests.eligible (by decide)
    (NameTests.eligible_depth.trans (by decide))) (by decide) (by decide)

def names (N b : Fin n) := rename (two N b) NameTests.nameSet

theorem namesMap (g : Fin n → Fin m) :
    rename g (names N b) = names (g N) (g b) := by
  rw [names,Line.rename_comp,SetArithmetic.two_map]; rfl

theorem namesSize (N b : Fin n) : depth (names N b) ≤ 460 :=
  (depth_rename _ _).le.trans NameTests.names_depth

private def test (x b : Fin n) := rename (two x b) NameTests.eligible

private def filterF (N L b : Fin n) :=
  HF.Formula.all (iffF (.mem 0 N.succ)
    (andF (.mem 0 L.succ) (test 0 b.succ)))

private theorem filterDepth (N L b : Fin n) : depth (filterF N L b) ≤ 470 := by
  have h := NameTests.eligible_depth
  simp only [filterF,test,iffF,depth_and,depth_rename,depth]
  omega

private theorem separate (law : closed n domainLaw ∈ Γ) (L b : Fin n) :
    Pf Γ (ex (filterF 0 L.succ b.succ)) 4 := by
  have r := PathSeparate.reopen NameTests.eligible (by decide)
    (NameTests.eligible_depth.trans (by decide)) L (fun _ => b) law
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at r
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases L (fun _ => b))) : Fin 4 → Fin (n+2)) ∘
      PathSeparate.indices 1 = two 0 b.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [e] at r
  exact r

private theorem enough {P : HF.Formula n} (s : depth P ≤ 500) :
    price P + 64 ≤ K := by unfold price K; omega

private theorem fitsHere {P : HF.Formula n} (s : depth P ≤ 500) :
    price P ≤ K := (Nat.le_add_right _ 64).trans (enough s)

private theorem dropGuard {p r s : HF.Formula n}
    (a : Pf Γ (iffF p (andF r s)) 2)
    (b : Pf (s :: Γ) r (2^110)) (sm : depth (iffF p (andF r s)) ≤ 500) :
    Pf Γ (iffF p s) (2^111) := by
  have u := sm
  simp only [iffF,depth_and,depth] at u
  have t : price (andF r s) ≤ K := fitsHere (by rw [depth_and]; omega)
  have j := ap (extra p (a.left (fitsHere sm))) (get (d:=0) List.mem_cons_self)
  have k := b.andI (get (d:=0) List.mem_cons_self) t
  have l := ap (extra s (a.right (fitsHere sm))) k
  have y := (j.right t).impI.enlarge
    (max_le le_rfl (fitsHere (by rw [depth]; omega))) le_rfl
  have z := l.impI.enlarge (max_le le_rfl (fitsHere (by rw [depth]; omega))) le_rfl
  exact pad (y.andI z (fitsHere (by simp only [depth_and,depth]; omega))) (by decide)

private theorem describesNames (h : Hit Γ (Order.Compose.uniform b) (2^100+3))
    (a : Pf Γ (level b L) 0) (z : Pf Γ (filterF N L b) 0) :
    Pf Γ (names N b) (2^111+4) := by
  let s := test 0 b.succ
  let Δ := Γ.map (rename Fin.succ)
  have k : Pf (s :: Δ) (test 0 b.succ) 0 := get List.mem_cons_self
  have sm : depth (test 0 b.succ) ≤ 500 :=
    (depth_rename ..).le.trans (NameTests.eligible_depth.trans (by decide))
  have e := fitsHere sm
  rw [test,NameTests.eligible,Line.rename_and,renIn] at k e
  have tr : Pf (s :: Δ) (GraphKit.Orders.inLevelF 0 b.succ) 24 := k.left e
  have m := h.push s
  rw [renUniform] at m
  have w := carry (added s Γ) a
  rw [renLevel] at w
  have l := memOfIn m w tr
  have size := filterDepth N L b
  have pair := dropGuard (z.fresh.enlarge (max_le le_rfl (fitsHere (size.trans (by decide))))
      le_rfl) (pad l (by decide)) (by rw [filterF,depth] at size; omega)
  have cap := fitsHere ((namesSize N b).trans (by decide))
  simp only [names,NameTests.nameSet,GraphKit.Orders.setF,rename,
    Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at cap ⊢
  exact pair.allI.enlarge (max_le le_rfl cap) le_rfl

theorem nameDomain (g : Ground Γ) (o : Pf Γ (ordinalFormula b) 536)
    (l : Hit Γ (ex (level b.succ 0)) 1024) (law : closed n domainLaw ∈ Γ) :
    Pf Γ (ex (names 0 b.succ)) (2^112) := by
  let p := level b.succ 0
  let r := filterF 0 1 b.succ.succ
  have h := (g.uniformAt o).push p
  rw [renUniform] at h
  have j : closed (n+1) domainLaw ∈ p :: Γ.map (rename Fin.succ) := by
    have u := added p Γ _ law
    rw [closed,Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext fun i => i.elim0] at u
    exact u
  have a := separate j 0 b.succ
  have c := h.push r
  have t := carry (added r _) l.opened.pf
  rw [renUniform] at c
  rw [renLevel] at t
  have v := describesNames (N:=0) (L:=1) c t (get List.mem_cons_self)
  have cap (i : Fin n) : price (ex (names 0 i.succ)) + 64 ≤ K :=
    enough (by have w := namesSize 0 i.succ; rw [depth_ex]; omega)
  have cap₁ : price (ex (names 0 b.succ.succ)) + 64 ≤ K :=
    enough (by have w := namesSize 0 b.succ.succ; rw [depth_ex]; omega)
  have y := a.exE (q:=ex (names 0 b.succ.succ)) (v.exFresh ((Nat.le_add_right _ 64).trans cap₁))
      (enough (by have w := filterDepth 0 (Fin.succ 0) b.succ.succ; rw [depth_ex]; omega)) cap₁
  have u : Pf (p :: Γ.map (rename Fin.succ)) (rename Fin.succ (ex (names 0 b.succ)))
      (max 4 (2^111+4+12)+48) := by
    rw [Line.rename_ex,namesMap]; exact y
  exact pad (l.pf.exE u (room l.size) (cap b)) (by decide)

/-- The original number and every registered law remain in scope after
the graph and five pairs of forcing tables have been opened. -/
theorem original (i : Force.extend f (context Ω) Γ) :
    Force.extend (fun _ => f 18) (Line.acceptable :: Ω) Γ := by
  have j := Force.comp (extension Ω) i
  have k : Force.extend (shiftSlots 1 8) (Line.acceptable :: Ω) (retained Ω) :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have u := Force.comp k j
  rw [show ((f ∘ shiftSlots 9 10) ∘ shiftSlots 1 8) = (fun _ => f 18)
    from funext (Fin.cases rfl fun x => x.elim0)] at u
  exact u

theorem retainedDomain (law : closedAtInput domainLaw ∈ Ω)
    (i : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (ex (names 0 (f 16).succ)) (2^112) := by
  have r := original i _ (.tail _ (setupKept law))
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 = Fin.elim0
    from funext fun i => i.elim0] at r
  have u := (graphFacts i).1
  have g := (groundAt Ω).map i
  have k := (PinBuild.threeCuts g u (tables i)).2.2.big
  exact nameDomain g (PinBuild.ordinal k) (Decide.NameLevel.ofAnchor (a:=graphMap f) u) r

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
