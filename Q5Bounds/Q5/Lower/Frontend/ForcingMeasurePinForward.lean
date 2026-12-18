import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinHead

/-! # Forward transport from the image of a projection

Use a cut for the pin edge and another for validity of the image. Neither
proof must be squeezed into the height T for a direct use of persistence.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

def Preserves (Γ : List (HF.Formula n)) (E F : Site n) (e : Fin n) (h : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ d y, Pf Δ (valid (E.map f) d) T → Pf Δ (entry (f e) d y) 0 →
      Pf Δ (valid (F.map f) y) h

private theorem costTr (sm : depth a ≤ 2^220) (F : Site n) (q : Fin n) (τ : Fin r → Fin n) :
    price (tr F q τ a) + 64 ≤ K := by
  have ht : depth (tr F q τ a) ≤ 86 + 4*depth a := Line.Ground.depth_bound ..
  unfold price K
  omega

private theorem extendId (b : HF.Formula n) (Γ : List (HF.Formula n)) :
    Force.extend id Γ (b :: Γ) := by
  intro u i
  rw [renameId]
  exact .tail _ i

theorem At.fromImage (A : At Γ E F e p q) (vc : Pf Γ (valid E c) T)
    (qc : Pf Γ (edge F q c) h) (u : Pf Γ (entry e c y) 0)
    (vy : Pf Γ (valid F y) h) (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (yes : Pf Γ (tr F y τ a) h) : Pf Γ (tr F q τ a) (h+14) := by
  have old : T ≤ h := (by decide : T ≤ 2*T).trans large
  have qy : Pf Γ (edge F q y) (h+11) :=
    Force.pad (Pin.applyAt A.pin (Force.pad vc old) (Force.pad A.vq old)
      (Force.pad A.qp old) qc (Force.pad u (Nat.zero_le h))) (by omega)
  let Δ := edge F q y :: Γ
  let Θ := valid F y :: Δ
  have j : Force.extend id Γ Θ :=
    Force.comp (extendId (edge F q y) Γ) (extendId (valid F y) Δ)
  have L : Laws Θ F := Force.Laws.map A.final j
  have v : Pf Θ (valid F y) T := Force.get List.mem_cons_self
  have r : Pf Θ (edge F q y) T := Force.get (.tail _ List.mem_cons_self)
  have step := Force.persistBound (base:=2*T) (cap:=2^220) (by decide) (by decide)
    L sm v (carryValid j A.vq) r large (carryTr j yes)
  have out : Pf Θ (tr F q τ a) (h+4) := step
  have vy' : Pf Δ (valid F y) h := vy.weaken (fun _ i => .tail _ i)
  have ht := costTr sm F q τ
  have hd : depth (edge F q y) = 24 := rfl
  exact (qy.cut (vy'.cut out)).enlarge
    (by simp only [price,depth,hd,valid,K] at ht ⊢; omega) (by omega)

/-- Choose the graph image locally, then discharge it and the source
test. The projection edge q ≤ c is in the final order. -/
theorem At.forward (A : At Γ E F e p q) (vc : Pf Γ (valid E c) T)
    (qc : Pf Γ (edge F q c) h) (total : Total Γ E e h)
    (ok : Preserves Γ E F e h) (M : Moves Γ E F e σ τ a h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h) (yes : Pf Γ (tr E c σ a) h) :
    Pf Γ (tr F q τ a) (h+65) := by
  let Δ := tr E c σ a :: Γ
  let Θ := entry e.succ c.succ 0 :: Δ.map (rename Fin.succ)
  have i : Force.extend id Γ Δ := extendId _ _
  have j : Force.extend Fin.succ Δ Θ := fun _ z => .tail _ (List.mem_map_of_mem z)
  have k : Force.extend Fin.succ Γ Θ := Force.comp i j
  have y : Pf Δ (image e c) h := total i c (carryValid i vc)
  have x : Pf Δ (tr E c σ a) 0 := Force.get List.mem_cons_self
  have u : Pf Θ (entry e.succ c.succ 0) 0 := Force.get List.mem_cons_self
  have v := carryValid k vc
  have b := M k c.succ 0 v u (carryTr j x)
  have t := (A.map k).fromImage v (carryEdge k qc) u (ok k c.succ 0 v u) sm large b
  have out : Pf Θ (rename Fin.succ (tr F q τ a)) (h+14) := by
    rw [tr,Line.Ground.renameTranslate]
    exact t
  have z := y.exE (q:=tr F q τ a) out (of_decide_eq_true rfl) (costTr sm F q τ)
  have left := costTr sm E c σ
  have right := costTr sm F q τ
  exact (yes.cut z).enlarge
    (by simp only [price,depth] at left right ⊢; omega) (by omega)

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

theorem forwardAt {k : Nat} (i : Force.extend α (HeadSite.expanded Ω) Γ)
    (info : SiteInfo Ω) (R S : Fin n)
    (vq : Pf Γ (valid (targetSite α) q) T)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) T)
    (vc : Pf Γ (valid (sourceSite α R S) c) T)
    (qc : Pf Γ (edge (targetSite α) q c) h)
    (im : Pf Γ (entry (α 5) (α 3) y) k) (cost : k+8 ≤ h)
    (ok : Preserves Γ (sourceSite α R S) (targetSite α) (α 5) h)
    (M : Moves Γ (sourceSite α R S) (targetSite α) (α 5) σ τ a h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (yes : Pf Γ (tr (sourceSite α R S) c σ a) h) :
    Pf Γ (tr (targetSite α) q τ a) (h+65) := by
  have down : Pf Γ (downward (α 5)) T :=
    Force.pad (carry i (downwardAt Ω)) (by decide)
  have all : Total Γ (sourceSite α R S) (α 5) h :=
    totalOfCarrier (E:=sourceSite α R S) down im cost large
  exact (headAt i info R S vq qp).forward vc qc all ok M sm large yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
