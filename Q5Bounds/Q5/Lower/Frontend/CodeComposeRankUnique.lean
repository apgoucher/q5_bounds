import Q5Bounds.Q5.Lower.Frontend.CodeComposeRank
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgreeRows

/-! # Two rank computations of the same set have the same output

Apply the one-sided inclusion in both orders, with the same arbitrary
member as input. Extensionality and one set induction instance then give
the closed univalence law.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth)
open Force (Pf get ap pad carry)
open Line.Ground (inductionF progressiveF beforeF)
variable {n : Nat} {Γ : List (HF.Formula n)} {s u v : Fin n}

def Inclusion : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {s u v x : Fin n}, EqEnv Γ →
    Pf Γ (prior s) 0 → Pf Γ (rank s u) 0 → Pf Γ (rank s v) 0 →
    Pf Γ (.mem x u) 0 → Pf Γ (.mem x v) 1024

private theorem direction (inc : Inclusion) (eq : EqEnv Γ)
    (ih : Pf Γ (prior s) 0) (l : Pf Γ (rank s u) 0) (r : Pf Γ (rank s v) 0) :
    Goal (Γ.map (rename Fin.succ))
      ((HF.Formula.mem 0 u.succ).imp (.mem 0 v.succ)) 1026 := by
  let P := HF.Formula.mem 0 u.succ
  have i := added P Γ
  have h := carry i ih
  have a := carry i l
  have b := carry i r
  rw [renPrior] at h
  rw [renRank] at a b
  exact (done (inc (x:=0) (eq.next P) h a b (get List.mem_cons_self))).imp

private theorem agree (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ih : Pf Γ (prior s) 0) (l : Pf Γ (rank s u) 0) (r : Pf Γ (rank s v) 0) :
    Pf Γ (.eq u v) 1055 := by
  have both := ((direction inc eq ih l r).leftRight (direction inc eq ih r l)).all
  exact ap (Decide.CheckUnique.extAt (get (d:=0) ext) u v) (both (of_decide_eq_true rfl))

private theorem holdsAt (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ih : Pf Γ (prior s) 0) : Pf Γ (holds s) 1067 := by
  let L := rank s.succ.succ 1
  let R := rank s.succ.succ 0
  let Δ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have fresh := Force.comp (up Γ) (up (Γ.map (rename Fin.succ)))
  have h := carry fresh ih
  rw [renPrior] at h
  have env : EqEnv (R::L::Δ) := (eq.fresh.fresh.push L).push R
  have ext' : closed (n+2) (PureZFCore.sentence .extensionality) ∈ R::L::Δ :=
    .tail _ (.tail _ (fresh _ ext))
  have res := agree (s:=s.succ.succ) (u:=1) (v:=0) inc env ext'
    (extra R (extra L h)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have proof : Goal Γ (holds s) 1067 := (done res).imp.imp.all.all
  exact proof (small (holdDepth s))

private theorem progress (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ) :
    Pf Γ (.all (.imp (prior 0) (holds 0))) 1073 := by
  let P := prior (0 : Fin (n+1))
  have p := holdsAt (s:=0) inc (eq.next P) ((added P Γ) _ ext) (get List.mem_cons_self)
  have q : Goal Γ (.all (.imp (prior 0) (holds 0))) 1073 := (done p).imp.all
  have h := holdDepth (0 : Fin (n+1))
  have k := holdDepth (0 : Fin (n+2))
  exact q (by simp only [prior,depth]; omega)

theorem unique (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (i : closed n (inductionF Q) ∈ Γ) :
    Pf Γ (rename Fin.elim0 (GraphCollect.Assemble.Gap.univalent GraphKit.rankFormula)) 1500 := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get i
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renHolds] at a
  have all : Pf Γ (.all (holds 0)) 1074 := ap a (progress inc eq ext)
  change Pf Γ (rename Fin.elim0 (.all (holds 0))) 1500
  rw [rename,renHolds]
  exact pad all (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
