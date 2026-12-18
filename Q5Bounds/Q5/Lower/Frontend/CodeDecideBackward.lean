import Q5Bounds.Q5.Lower.Frontend.CodeDecideRegular

/-! # Reverse half of forced successor, using membership regularity -/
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

variable {b : Fin n}

private theorem avoid (A : Foundation.Data Γ w) (E : Extension Γ w y z)
    (vq : Pf Γ (valid w q) 512) (xy : Pf Γ (eqAt w q x y) (T+32))
    (no : Pf Γ (notMem w q b z) 512) :
    Pf Γ (notMem w q b x) (H+1100) := by
  apply pad (belowI (σ:=two b x) (a:=.mem 0 1) (b:=.bot)
    (d:=H+1000) (by decide) ?_) (by omega)
  intro m Δ f i p vp pq mem
  rw [SetArithmetic.two_map] at mem
  have d := A.map i
  have xy' := d.lowerEq (carryValid i vq) vp pq (carryEq i xy)
  have h : Pf Δ (memAt (w.map f) p (f b) (f x)) 512 := mem
  have m' := transport d vp (ap (d.here.refl p (f b)) vp) xy' h
  have l := self d.order (pad vp (by decide))
  apply pad (Foundation.witness (k:=H+800) m' (pad vp (by decide)) l ?_) (by decide)
  intro r Λ g j s c vs sp act bc
  have a := d.map j
  have q' := carryValid (comp i j) vq
  have sq := Foundation.chain a (pad q' (by decide))
    (pad (carryValid j vp) (by decide)) (pad vs (by decide)) sp (carryEdge j pq)
  have e := E (comp i j)
  have cz := e.incl s c vs act
  have bz := assignChild a vs cz bc
  have n := carryNotMem (comp i j) no
  exact pad (denyMem vs sq n bz) (by decide)

theorem backward (A : Foundation.Data Γ w) (E : Extension Γ w y z)
    (vt : Pf Γ (valid w t) 512) (xy : Pf Γ (eqAt w t x y) (T+20))
    (h : Pf Γ (either w t b x) 512) :
    Pf Γ (memAt w t b z) (H+2100) := by
  apply pad (regular (σ:=two b z) (d:=H+2000) A vt (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qt no
  rw [SetArithmetic.two_map] at no
  have n : Pf Δ (notMem (w.map f) q (f b) (f z)) 512 := no
  have d := A.map i
  have eq := d.lowerEq (carryValid i vt) vq qt (carryEq i xy)
  have a := avoid d (E.map i) vq (pad eq (by decide)) n
  have u := carryTr i h
  rw [SetArithmetic.two_map] at u
  have bx := Force.mp (σ:=two (f b) (f x)) (a:=N (.mem 0 1)) (b:=.eq 0 1)
    (e:=H+1100) (by decide) u (pad vq (by decide)) (pad qt (by decide)) a
  have by' := ap (ap (ap (d.here.trans q (f b) (f x) (f y)) vq) bx) eq
  have bz := assignChild d vq ((E i).own q vq) by'
  have qq := self d.order (pad vq (by decide))
  exact pad (denyMem vq qq n bz) (by decide)

end Q5Bounds.Frontend.SetProof.Decide
end
