import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOrdinaryBase
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationOpen

/-! # Ordinary membership induction in the hereditary quotient -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.ForcedFinish
open Line (read read_rank)
open Line.Ground (old beforeF progressiveF inductionF)
open CodeInduction.Quot (nm lit ep mem memOpen pick epRank pickRank)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Proof
open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.Ground.shiftRead from Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
open private Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F G : Ctx} {Γ : Assumptions F} {n k d e : Nat}
  {φ : HF.Formula (n+1)}
namespace RawInduction
variable {σ : Fin n → Id F} {x y z : Id F}

open GroundMatrix.Equality (Laws)
open CodeInduction.Quot.Move (eqAt)
open private CodeInduction.Quot.moveEp from Q5Bounds.Q5.Lower.Frontend.CodeQuotient

theorem applyProgress (hh : depth φ ≤ bound) (a : Laws Γ 16000 14900)
    (h : Deduction Γ (ihAt φ x σ) A 100)
    (gx : Deduction Γ (guard (nm x)) 16000 100)
    (gy : Deduction Γ (guard (nm y)) 16000 100)
    (eq : Deduction Γ (nameEquality (nm y) (nm x)) 16000 100)
    (prog : Deduction Γ (read (progressiveF φ) (vec σ)) A 100) :
    Deduction Γ (value φ y σ) A 15018 := by
  have b : 34+4*depth (progressiveF φ) ≤ A := by
    simp only [progressiveF,beforeF,depth,depth_rename,A]
    unfold bound at hh
    omega
  have f := Line.CheckChild.applyAll (ρ:=vec σ) b prog (gy.enlarge (by decide) le_rfl)
  rw [Line.read_imp] at f
  exact (f.mp (earlier hh a h gx gy eq)).enlarge (by decide) le_rfl

theorem rawStep (hh : depth φ ≤ bound) (a : Laws Γ 16000 14500)
    (prog : Deduction Γ (read (progressiveF φ) (vec σ)) A 1) :
    Deduction (CodeInduction.scope Γ (testAt φ .here (next σ))) (testAt φ .here (next σ)) A A := by
  let Θ := CodeInduction.scope Γ (testAt φ .here (next σ))
  let x : Id (.raw :: F) := .here
  let Δ := nameEquality top (nm (inc x)) :: guard top :: liftHyps .raw Θ
  have ax : Laws Θ 16000 14503 := ((a.lift .raw).weaken _).weaken _
  have ay : Laws Δ 16000 14900 :=
    (((ax.lift .raw).weaken _).weaken _).enlarge le_rfl (by decide)
  have gx : Deduction Θ (guard (nm x)) 0 0 := .hyp .here
  have ih : Deduction Θ (ihAt φ x (next σ)) 0 0 := by
    change Deduction Θ (ihAt φ .here (next σ)) 0 0
    rw [← childrenEq]
    exact .hyp (.there .here)
  have p := prog.lift .raw
  rw [Line.Ground.shiftRead] at p
  have p' : Deduction Θ (read (progressiveF φ) (vec (next σ))) A 4 :=
    (p.weaken _).weaken _
  have hi := ih.lift .raw
  have hx := gx.lift .raw
  have hp := p'.lift .raw
  rw [shiftIH] at hi
  rw [Line.Gen.wkGuard] at hx
  rw [Line.Ground.shiftRead] at hp
  have yes := applyProgress (x:=inc x) (y:=.here) (σ:=next (next σ)) hh ay
    (((hi.weaken _).weaken _).enlarge (by decide) (by decide))
    (((hx.weaken _).weaken _).enlarge (by decide) (by decide))
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide))
    (((hp.weaken _).weaken _).enlarge le_rfl (by decide))
  change Deduction Θ (testAt φ .here (next σ)) A A
  rw [testEq]
  apply yes.intro.intro.allI.enlarge _ (by decide)
  have r := valueRank hh .here (next (next σ))
  have e : formulaRank (nameEquality (top : Raw (.raw :: .raw :: F)) (nm (inc x))) ≤ 18 := by
    change formulaRank (nameEquality (nm .here) (nm (inc x))) ≤ 18
    rw [eqAt]
    exact epRank _ _
  simp only [formulaRank,rank_guard,A]
  omega

theorem fromStrong (hh : depth φ ≤ bound) (a : Laws Γ 16000 14500)
    (all : Deduction Γ (hereditary (node (testAt φ .here (next σ)))) (A+512) (A+512)) :
    Deduction Γ (read (.all φ) (vec σ)) (A+512) (A+530) := by
  let Δ := guard top :: liftHyps .raw Γ
  have id' : Laws Δ 16000 14502 := (a.lift .raw).weaken _
  have gx : Deduction Δ (guard (nm .here)) 16000 14502 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have eq := id'.identity gx
  have b := testRank hh .here (next σ)
  have claim : Deduction Δ (testAt φ .here (next σ)) (A+512) (A+517) := by
    unfold hereditary at all
    have one := (Local.Owner.opened all).weaken (guard top)
    apply (one.mp gx).right.enlarge _ (by decide)
    simp only [formulaRank,CodeInduction.node,CodeInduction.H,rank_guard,A]
    omega
  have room : 34+4*depth (strengthened φ) ≤ A+512 := by
    rw [strengthDepth]
    unfold bound at hh
    unfold A
    omega
  have one := Line.CheckChild.applyAll (ρ:=cons .here (next σ)) room claim
    (gx.enlarge (by decide) le_rfl)
  rw [Line.read_imp,Line.read_rename,skip,Line.read_ambient (.eq _ _)] at one
  have yes := one.mp eq
  rw [Line.Ground.readAll]
  apply yes.intro.allI.enlarge _ (by decide)
  have c := Line.read_rank φ (cons .here (next σ))
  unfold bound at hh
  simp only [formulaRank,rank_guard,A]
  omega

theorem openInduction (hh : depth φ ≤ bound)
    (a : Laws Γ 16000 14400) (f : F.length ≤ 100) (g : Γ.length ≤ 200)
    (σ : Fin n → Id F) :
    Deduction Γ (read (inductionF φ) (vec σ)) (2^255) (A+540) := by
  let Δ := read (progressiveF φ) (vec σ) :: Γ
  have la : Laws Δ 16000 14500 := (a.weaken _).enlarge le_rfl (by decide)
  have h : Deduction Δ (read (progressiveF φ) (vec σ)) A 1 :=
    (Deduction.hyp .here).enlarge (by decide) (by decide)
  have rk := testRank hh .here (next σ)
  have ind := CodeInduction.strong (Γ:=Δ) (testAt φ .here (next σ)) (rk.trans (by decide : 2^253+26 ≤ A)) (rawStep hh la h)
  have len : Δ.length ≤ 201 := Nat.succ_le_succ g
  have yes := fromStrong (σ:=σ) hh la (ind.enlarge (by omega) (by omega))
  have b := Line.read_rank (inductionF φ) (vec σ)
  rw [Line.Ground.depth_induction] at b
  rw [inductionF,Line.read_imp] at b ⊢
  apply yes.intro.enlarge _ (by decide)
  unfold bound at hh
  unfold A
  omega

def available (p : HF.Formula n) (d : Nat) :=
  ∀ {F : Ctx} {Γ : Assumptions F} {l : Nat},
    Laws Γ 16000 l → l ≤ 14150+2*n → F.length ≤ 64+n → Γ.length ≤ 160+n →
    ∀ σ : Fin n → Id F, Deduction Γ (read p (vec σ)) (2^255) d

theorem bindOne {p : HF.Formula (n+1)} (sm : depth p ≤ bound+40)
    (u : available p d) : available (.all p) (d+2) := by
  intro F Γ l a f g h σ
  let Δ := guard top :: liftHyps .raw Γ
  have v : Laws Δ 16000 (l+2) := (a.lift .raw).weaken _
  let τ : Fin (n+1) → Id (.raw :: F) := Fin.cases .here (next σ)
  have t := u v (by omega) (by rw [List.length_cons]; omega)
    (by simp only [Δ,liftHyps,List.length_map,List.length_cons]; omega) τ
  have c : vec τ = Fin.cases top (old ∘ vec σ) := funext (Fin.cases rfl fun _ => rfl)
  rw [c] at t
  rw [Line.Ground.readAll]
  apply t.intro.allI.enlarge _ le_rfl
  have b := Line.read_rank p (Fin.cases top (old ∘ vec σ))
  unfold bound at sm
  simp only [formulaRank,rank_guard]
  omega

theorem closeAvailable {p : HF.Formula n} (sm : depth p + n ≤ bound+40)
    (u : available p d) :
    Deduction start (read (close p) Fin.elim0) (2^255) (d+2*n) := by
  induction n generalizing d with
  | zero =>
    have h := u GroundMatrix.Equality.startLaws (by decide) (by decide)
      (by decide +kernel) Fin.elim0
    have t : vec (Fin.elim0 : Fin 0 → Id base) = Fin.elim0 := funext (fun i => i.elim0)
    rw [t] at h
    exact h
  | succ n ih =>
    have b := ih (p:=.all p) (by rw [depth]; omega) (bindOne (by omega) u)
    exact b.enlarge le_rfl (by omega)

end RawInduction

theorem ordinary (φ : HF.Formula (n+1)) (arity : n ≤ 32) (small : depth φ ≤ 2^251) :
    Deduction start (read (close (inductionF φ)) Fin.elim0) (2^256) (2^254) := by
  have u : RawInduction.available (inductionF φ) (RawInduction.A+540) := by
    intro F Γ l a f g h σ
    exact RawInduction.openInduction small (a.enlarge le_rfl (by omega))
      (by omega) (by omega) σ
  have b : depth (inductionF φ) + n ≤ RawInduction.bound + 40 := by
    rw [Line.Ground.depth_induction,RawInduction.bound]
    omega
  exact (RawInduction.closeAvailable b u).enlarge (by decide)
    (by unfold RawInduction.A; omega)

end Q5Bounds.Frontend.SetProof.Foundation
end
