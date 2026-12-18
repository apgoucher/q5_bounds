import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerStages

/-! # Dense rows for the two rank decisions

Each row j asks that, if its child can be forced into y below s, s
already forces it into y. The test is vacuous on malformed rows.
If any extension has the requested membership, use that extension.
Its witness works for every decoding of the row by ordered-pair
injectivity. Otherwise use s itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def settled (w : Site n) (j y s : Fin n) : HF.Formula n :=
  let W := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  .all (.all (.all ((op 2 1 j.succ.succ.succ).imp
    ((Force.valid W 0).imp ((edge W 0 s.succ.succ.succ).imp
      ((memAt W 0 2 y.succ.succ.succ).imp (memAt W s.succ.succ.succ 2 y.succ.succ.succ)))))))

theorem settledMap (f : Fin n → Fin m) :
    rename f (settled w j y s) = settled (w.map f) (f j) (f y) (f s) := by
  simp only [settled,rename,Atoms.EqLogic.renMem]
  rfl

theorem settledSize (w : Site n) (j y s : Fin n) : depth (settled w j y s) ≤ 100 := by
  let W := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  have m₁ : depth (memAt W 0 2 y.succ.succ.succ) ≤ 86 := Atoms.Mem.memDepth ..
  have m₂ : depth (memAt W s.succ.succ.succ 2 y.succ.succ.succ) ≤ 86 := Atoms.Mem.memDepth ..
  have o := Decide.Graph.ordDepth 2 1 j.succ.succ.succ
  unfold W at m₁ m₂
  simp only [settled,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem read (h : Pf Γ (settled w j y s) 512) (o : Pf Γ (op x c j) 24)
    (vt : Pf Γ (Force.valid w t) 512) (ts : Pf Γ (edge w t s) d)
    (m : Pf Γ (memAt w t x y) e) :
    Pf Γ (memAt w s x y) (max (max d e) 1024+4) := by
  have g := Hit.mk h ((settledSize ..).trans (by decide))
  unfold settled at g
  have a := g.atSlot x
  rw [rename] at a
  have b := a.atSlot c
  rw [rename,rename] at b
  have v := b.atSlot t
  simp only [rename,Atoms.EqLogic.renMem] at v
  have k : Pf Γ ((op x c j).imp ((Force.valid w t).imp ((edge w t s).imp
      ((memAt w t x y).imp (memAt w s x y))))) 518 := v.pf
  exact pad (ap (ap (ap (ap k o) vt) ts) m) (by omega)

private theorem write
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x c t, Pf Δ (op x c (f j)) 24 →
      Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (edge (w.map f) t (f s)) 512 →
      Pf Δ (memAt (w.map f) t x (f y)) 0 → Pf Δ (memAt (w.map f) (f s) x (f y)) d) :
    Pf Γ (settled w j y s) (d+20) := by
  let f : Fin n → Fin (n+3) := Fin.succ ∘ Fin.succ ∘ Fin.succ
  let W := w.map f
  let Δ := (Γ.map (rename Fin.succ)).map (rename Fin.succ) |>.map (rename Fin.succ)
  let Ξ := memAt W 0 2 (f y) :: edge W 0 (f s) :: Force.valid W 0 :: op 2 1 (f j) :: Δ
  have e : Force.extend f Γ Ξ := by
    have k {m : Nat} (Γ : List (HF.Formula m)) : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ h => List.mem_map_of_mem h
    have l := comp (comp (k Γ) (k _)) (k _)
    exact fun a h => .tail _ (.tail _ (.tail _ (.tail _ (l a h))))
  have p := body e 2 1 0 (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact (done p).imp.imp.imp.imp.all.all.all ((settledSize ..).trans (by decide))

private theorem move (E : Order.EqEnv Γ) (e : Pf Γ (.eq x a) 600)
    (m : Pf Γ (memAt w t x y) 0) : Pf Γ (memAt w t a y) 2048 := by
  let P := memAt (w.map Fin.succ) t.succ 0 y.succ
  let ρ : Fin (n+1) → Fin n := Fin.cases x id
  let σ : Fin (n+1) → Fin n := Fin.cases a id
  have sz : depth P ≤ 86 := Atoms.Mem.memDepth ..
  have k : ∀ i, Pf Γ (.eq (ρ i) (σ i)) 600 := Fin.cases e fun j => pad (E.refl j) (by decide)
  have h := E.substitute P (sz.trans (by decide)) ρ σ k
  simp only [P,Atoms.EqLogic.renMem] at h
  have l : Pf Γ ((memAt w t x y).imp (memAt w t a y)) (600+69+12*depth P) := h
  exact pad (ap l m) (by omega)

theorem atHit (E : Order.EqEnv Γ) (o : Pf Γ (op x c j) 24)
    (m : Pf Γ (memAt w t x y) 0) : Pf Γ (settled w j y t) 2068 := by
  refine write (d:=2048) ?_
  intro l Δ f k x' c' t' o' _ _ _
  have e := (Union.Read.matchRow (E.map k) (x:=f x) (y:=f c) (carry k o) o').1
  exact move (E.map k) e (carryMem k m)

theorem dense (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vr : Pf Γ (Force.valid w r) 512) (j y : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s, Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (edge (w.map f) s (f r)) (2^239) →
      Pf Δ (settled (w.map f) (f j) (f y) s) 2068 → Pf Δ .bot d) :
    Pf Γ .bot (d+40) := by
  let P := settled w j y r
  have k := Force.addContext Γ P
  have p := go k r (carryValid k vr) (pad (ap ((O.map k).refl r) (carryValid k vr)) (by decide))
    (get List.mem_cons_self)
  have l : Pf Γ P (d+10+20) := by
    refine write (d:=d+10) ?_
    intro m Δ f e x c t o vt tr h
    have bad := go e t vt (pad tr (by decide)) (atHit (E.map e) o h)
    have size : depth (memAt (w.map f) (f r) x (f y)) ≤ 86 := by
      exact Atoms.Mem.memDepth ..
    apply (Order.extra ((memAt (w.map f) (f r) x (f y)).imp .bot) bad).impI.classical.enlarge _ (by omega)
    simp only [price, depth, K]
    omega
  apply (l.cut p).enlarge _ (by omega)
  have := settledSize w j y r
  unfold P Force.K price
  rw [depth,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
