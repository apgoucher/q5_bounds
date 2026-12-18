import Q5Bounds.Q5.Lower.Frontend.CodeDecideRegular

/-! # Forward half of forced successor, using equality regularity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

variable {s b c : Fin n}

private theorem oldChild (A : Foundation.Data Γ w) (vs : Pf Γ (valid w s) 512)
    (sq : Pf Γ (edge w s q) H) (bc : Pf Γ (eqAt w s b c) 512)
    (yx : Pf Γ (eqAt w s y x) H) (no : Pf Γ (notMem w q b x) 512) :
    Pf Γ (N (child w s c y)) (H+1500) := by
  have i := addContext Γ (child w s c y)
  have a : Pf (child w s c y :: Γ) (child w s c y) H := get List.mem_cons_self
  have v := carryValid i vs
  have m := assignChild (A.map i) v a (carryEq i bc)
  have g := transport (A.map i) v (ap ((A.map i).here.refl s b) v) (carryEq i yx) m
  have bad := denyMem v (carryEdge i sq) (carryNotMem i no) g
  apply bad.impI.enlarge _ (by decide)
  have h := Atoms.EqLogic.activeDepth w s c y
  simp only [price,child,depth,K]; omega

private theorem impossible (A : Foundation.Data Γ w) (E : Step Γ w y z)
    (vs : Pf Γ (valid w s) 512) (sq : Pf Γ (edge w s q) H) (sp : Pf Γ (edge w s p) 512)
    (act : Pf Γ (child w s c z) 512) (bc : Pf Γ (eqAt w s b c) 512)
    (yx : Pf Γ (eqAt w s y x) H) (no : Pf Γ (notMem w q b x) 512)
    (ne : Pf Γ (notEq w p b x) 512) : Pf Γ .bot (H+1600) := by
  have cy := ap (E.split s c vs act) (oldChild A vs sq bc yx no)
  have by' := ap (ap (ap (A.here.trans s b c y) vs) bc) cy
  have bx := ap (ap (ap (A.here.trans s b y x) vs) by') yx
  exact pad (denyEq vs sp ne bx) (by decide)

theorem forward (A : Foundation.Data Γ w) (E : Extension Γ w y z)
    (vt : Pf Γ (valid w t) 512) (yx : Pf Γ (eqAt w t y x) (T+20))
    (m : Pf Γ (memAt w t b z) 512) :
    Pf Γ (either w t b x) (H+2000) := by
  apply pad (belowI (σ:=two b x) (a:=N (.mem 0 1)) (b:=.eq 0 1)
    (d:=H+1900) (by decide) ?_) (by omega)
  intro l Λ g j q vq qt no
  rw [SetArithmetic.two_map] at no ⊢
  apply pad (regular (d:=H+1800) (A.map j) vq (.eq 0 1) (by decide) ?_) (by decide)
  intro r Θ h k p vp pq ne
  rw [SetArithmetic.two_map] at ne
  have a := (A.map j).map k
  have vv := carryValid k vq
  have tt := carryValid (comp j k) vt
  have pt := Foundation.chain a (pad tt (by decide)) (pad vv (by decide))
    (pad vp (by decide)) pq (carryEdge k qt)
  have m' := Foundation.carryMem (comp j k) m
  apply pad (Foundation.witness (k:=H+1600) m' (pad vp (by decide)) pt ?_) (by decide)
  intro u Ξ f i s c vs sp act bc
  have d := a.map i
  have sq := Foundation.chain d (pad (carryValid i vv) (by decide))
    (pad (carryValid i vp) (by decide)) (pad vs (by decide)) sp (carryEdge i pq)
  have st := Foundation.chain d (pad (carryValid i tt) (by decide))
    (pad (carryValid i vp) (by decide)) (pad vs (by decide)) sp (carryEdge i pt)
  have yx' := carryEq (comp (comp j k) i) yx
  have syx := d.lowerEq (carryValid i tt) vs st yx'
  have n : Pf Λ (notMem (w.map g) q (g b) (g x)) 512 := no
  have n' : Pf Θ (notEq ((w.map g).map h) p (h (g b)) (h (g x))) 512 := ne
  have e := E (comp (comp j k) i)
  have nm := carryNotMem (comp k i) n
  have nq := carryNotEq i n'
  exact impossible d e vs (pad sq (by decide)) sp act bc (pad syx (by decide)) nm nq

end Q5Bounds.Frontend.SetProof.Decide
end
