import Q5Bounds.Q5.Lower.Frontend.CodeJointSelect

/-! # Selecting by a formula at dense refinements -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryActive carryEq active)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q x y z h : Fin n} {σ : Fin 4 → Fin n} {f : Fin n → Fin m} {P : HF.Formula 5}
attribute [local irreducible] Force.tr

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

private theorem useLive {u : HF.Formula n} {k : Nat} (nx : Pf Γ (named w x) Decide.H)
    (sm : depth u ≤ 36086) (large : Decide.H ≤ k)
    (a : Pf (named w x :: Γ) u k) : Pf Γ u (k+3) := by
  apply (nx.cut a).enlarge _ (by omega)
  simp only [price,named,depth,Force.K]; omega

private theorem replaceAt (A : Foundation.Data Γ w) (s : depth P ≤ 9000)
    (v : Pf Γ (Force.valid w p) 512) (l : Live Γ w σ)
    (nx : Pf Γ (named w x) Decide.H) (ny : Pf Γ (named w y) Decide.H)
    (e : Pf Γ (eqAt w p x y) T) (u : Pf Γ (At w p x σ P) (12*T)) :
    Pf Γ (At w p y σ P) (36*T) := by
  have sm : depth (At w p y σ P) ≤ 36086 := by
    have a : depth (At w p y σ P) ≤ 86+4*depth P := by
      unfold At tr; exact Line.Ground.depth_bound ..
    omega
  apply pad (useLive (k:=34*T+3) nx sm (by decide) ?_) (by decide)
  have i := addContext Γ (named w x)
  apply useLive (k:=34*T) (Foundation.carryName i ny) sm (by decide)
  have j := addContext (named w x :: Γ) (named w y)
  have k := comp i j
  exact pad (substitute (A.map k) s (carryValid k v) (liveMap l k)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (carryEq k e) (carryAt k u)) (by decide)

theorem Filtered.includeAt (a : Filtered Γ w y h σ P)
    (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (m : Pf Γ (memAt w p x h) 512) : Pf Γ (memAt w p x y) (15*T) := by
  apply pad (regular (σ:=two x y) (d:=14*T) A v (.mem 0 1) (by decide) ?_) (by decide)
  intro n' Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have neg : Pf Δ (notMem (w.map f) q (f x) (f y)) 512 := no
  apply pad (Foundation.witness (k:=13*T) (Foundation.carryMem i m) vq qp ?_) (by decide)
  intro r Θ g j u t vu uq act eq
  have k := comp i j
  have D := A.map k
  have c := (a.extract k u t vu act).1
  have b := Decide.transport D vu (D.symmetry vu eq) (ap (D.here.refl u (g (f y))) vu)
    (childMember D vu c)
  exact pad (denyMem vu uq (carryNotMem j neg) b) (by decide)

theorem Filtered.keep (a : Filtered Γ w y h σ P)
    (A : Foundation.Data Γ w) (C : NameClosure Γ w) (s : depth P ≤ 9000)
    (v : Pf Γ (Force.valid w p) 512) (l : Live Γ w σ)
    (nx : Pf Γ (named w x) 512) (nh : Pf Γ (named w h) 512)
    (m : Pf Γ (memAt w p x h) 512) : Pf Γ (At w p x σ P) (39*T) := by
  apply pad (stableAt (σ:=Fin.cases x σ) (d:=38*T+10) A.order v (s.trans (by decide)) ?_)
    (by decide)
  apply belowI (d:=38*T) (by simp only [depth,B]; omega)
  intro n' Δ f i q vq qp no
  rw [show tr (w.map f) q (f ∘ Fin.cases x σ) .bot = .bot by unfold tr; rfl]
  apply pad (Foundation.witness (k:=37*T) (Foundation.carryMem i m) vq qp ?_) (by decide)
  intro r Θ g j u t vu uq act eq
  have k := comp i j
  have nt := C k u _ t vu (Foundation.carryName k nh) act
  have e := (a.extract k u t vu act).2
  have b := replaceAt (A.map k) s vu (liveMap l k) nt
    (pad (Foundation.carryName k nx) (by decide)) ((A.map k).symmetry vu eq) e
  have o := carryTr j no
  rw [show g ∘ (f ∘ Fin.cases x σ) = Fin.cases (g (f x)) ((g ∘ f) ∘ σ) from
    funext (Fin.cases rfl fun _ => rfl)] at o
  exact pad (conflictAt (s.trans (by decide)) vu uq o b) (by decide)

theorem Filtered.receive (a : Filtered Γ w y h σ P)
    (A : Foundation.Data Γ w) (C : NameClosure Γ w) (s : depth P ≤ 9000)
    (v : Pf Γ (Force.valid w p) 512) (l : Live Γ w σ)
    (nx : Pf Γ (named w x) 512) (ny : Pf Γ (named w y) 512)
    (m : Pf Γ (memAt w p x y) (2*T)) (e : Pf Γ (At w p x σ P) (2*T)) :
    Pf Γ (memAt w p x h) (45*T) := by
  apply pad (regular (σ:=two x h) (d:=44*T) A v (.mem 0 1) (by decide) ?_) (by decide)
  intro n' Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have neg : Pf Δ (notMem (w.map f) q (f x) (f h)) 512 := no
  apply pad (Foundation.witness (k:=43*T) (Foundation.carryMem i m) vq qp ?_) (by decide)
  intro r Θ g j u t vu uq act eq
  have k := comp i j
  have D := A.map k
  have nt := C k u _ t vu (Foundation.carryName k ny) act
  have vp := pad (carryValid k v) (show 512 ≤ T by decide)
  have vu' := pad vu (show 512 ≤ T by decide)
  have vq' := carryValid j vq
  have qp' := carryEdge j qp
  have link := Foundation.chain D vp (pad vq' (by decide)) vu' uq qp'
  have b := Force.down D.order (s.trans (by decide)) vp vu' (pad link (by decide)) (carryAt k e)
  have c := replaceAt D s vu (liveMap l k) (pad (Foundation.carryName k nx) (by decide))
    nt (pad eq (by decide)) (pad b (by unfold T; omega))
  have r := a.accept k u t vu act c
  have d := Decide.transport D vu (D.symmetry vu eq) (ap (D.here.refl u (g (f h))) vu)
    (childMember D vu r)
  exact pad (denyMem vu uq (carryNotMem j neg) d) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Select
end
