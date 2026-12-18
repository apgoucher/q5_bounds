import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPure

/-! # Projecting both graph laws from the same four witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}
open Order.Compose (Hit)
variable {L D z : Fin n}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-- Keep a single substitution through all the universal eliminations. -/
private theorem stepAt {k : Nat} {u : HF.Formula (k+1)} {v : Fin k → Fin n}
    (a : Hit Γ (rename v (.all u)) d) (x : Fin n) :
    Hit Γ (rename (Fin.cases x v) u) (d+2) := by
  have t := a.size
  rw [depth_rename] at t
  refine ⟨a.pf.specialise x ?_,?_⟩
  · unfold price K
    omega
  · rw [depth_rename]
    rw [depth] at t
    omega

private theorem twoAt {u : HF.Formula (n+2)}
    (h : Hit Γ (.all (.all u)) d) (p q : Fin n) :
    Hit Γ (rename (Fin.cases q (Fin.cases p id)) u) (d+4) := by
  have a : Hit Γ (rename id (.all (.all u))) d := by rwa [renameId]
  exact stepAt (stepAt a p) q

private theorem fourAt {u : HF.Formula (n+4)}
    (h : Hit Γ (.all (.all (.all (.all u)))) d) (p q t z : Fin n) :
    Hit Γ (rename (Fin.cases z (Fin.cases t (Fin.cases q (Fin.cases p id)))) u) (d+8) := by
  have a : Hit Γ (rename id (.all (.all (.all (.all u))))) d := by rwa [renameId]
  exact stepAt (stepAt (stepAt (stepAt a p) q) t) z

private theorem sixAt {u : HF.Formula (n+6)}
    (h : Hit Γ (.all (.all (.all (.all (.all (.all u)))))) d) (p q x a y b : Fin n) :
    Hit Γ (rename (Fin.cases b (Fin.cases y (Fin.cases a (Fin.cases x
      (Fin.cases q (Fin.cases p id)))))) u) (d+12) := by
  exact stepAt (stepAt (fourAt h p q x a) y) b

theorem bounds (h : Hit Γ (pairsOn M J) d) (l : d ≤ 320)
    (a : Pf Γ (entry J x y) 512) : Swap Γ M J x y := by
  have u : Hit Γ (andF (.mem x M) (andF (.mem y M) (entry J y x)))
      (max (d+24+4) 512+1) := (twoAt h.right x y).ap a
  exact ⟨pad u.left.pf (by omega), pad u.right.left.pf (by omega),
    pad a (by decide), pad u.right.right.pf (by omega)⟩

theorem permOn (h : Hit Γ (pairsOn M J) d) (l : d ≤ 320) : Perm Γ M J where
  ends := fun a => ⟨pad (bounds h l a).left (by decide),pad (bounds h l a).right (by decide)⟩
  back := fun a => pad (bounds h l a).back (by decide)
  total := by
    intro x a
    exact pad ((h.left.atSlot x).ap a).pf (by omega)

theorem fixAt (h : Hit Γ (fixes J L) d) (l : d ≤ 320)
    (a : Pf Γ (.mem x L) 0) : Pf Γ (entry J x x) 512 :=
  pad ((h.atSlot x).ap a).pf (by omega)

theorem useRules (h : Hit Γ (rules w M F H) 144) : Local Γ w M F H := by
  have c := h.right.right.left
  have n := h.right.right.right.left
  refine ⟨permOn h.left (by decide), permOn h.right.left (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a
    exact pad ((c.left.atSlot p).ap a).pf (by decide)
  · intro x a
    exact pad ((n.left.atSlot x).ap a).pf (by decide)
  · intro p q a b
    exact pad (((twoAt c.right p q).ap a).ap b).pf (by decide)
  · intro x y a b
    exact pad (((twoAt n.right x y).ap a).ap b).pf (by decide)
  · intro p q t u a b v hq k
    have u' := h.right.right.right.right.left
    have r := fourAt u' p q t u
    exact pad (((((r.ap a).ap b).ap v).ap hq).ap k).pf (by decide)
  · intro p q x a y b i j k v hq c'
    have u := h.right.right.right.right.right
    have r := sixAt u p q x a y b
    exact pad ((((((r.ap i).ap j).ap k).ap v).ap hq).ap c').pf (by decide)

theorem allRules (h : Hit Γ (rules w M F H) 144) : Laws Γ w M F H := by
  intro m Δ f i
  exact useRules (h.map i)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
