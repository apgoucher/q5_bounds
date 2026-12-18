import Q5Bounds.Q5.Lower.Frontend.ForcingSignedPreorder

/-! # Equality expansion and the forcing laws at arbitrary site slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and)
open Force (Pf Site valid K pad)
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)} {w : Site n}

/-- The three Collection instances can be used after any change of slots.
The two freshly bound arguments are the bounding domain and the family. -/
theorem Sets.expansionAt (sets : Sets Ω) (a : Instances Ω) (base : Closed Γ Ω)
    (w : Site n) : EqLogic.Expansion Γ w := by
  intro m Δ f j p x y
  let v := w.map f
  let Ξ := withDomain Δ v x y
  have i : Force.extend Fin.succ Δ Ξ := liftBind
  have i' : Force.extend Fin.succ Ξ (withFamily Δ v x y) := liftBind
  have k := Force.comp i i'
  have h := base.map j
  have e := sets.env h
  have bound := allBounded e (h _ sets.pairing) (sets.unions h) v x y
  have add : Adjoin (withFamily Δ v x y) (v.map (Fin.succ ∘ Fin.succ)) 0
      p.succ.succ x.succ.succ y.succ.succ := by
    refine adjoinWith (h.map k) (decode (e.map k)) sets.pairing ?_ _ _ _ _ _
    intro m' Δ' g l v' L k'
    exact pad (sets.filtered ((h.map k).map l) v' L k') (by decide)
  have r := Equation.reverse (p:=p) (pad bound (by decide)) (instances (h.map i) a _ _) add
  have u := Equation.forward Δ v p x y
  have lo := EqLogic.eqDepth v p x y
  have hi := bothDepth v p x y
  have pair := u.andI r (by simp only [price,depth_and,backwards,depth,K]; omega)
  apply (pair.weaken (Θ:=valid v p :: Δ) fun _ t => .tail _ t).impI.enlarge _ (by decide)
  simp only [price,depth_and,backwards,depth,K,valid]; omega

theorem lawsAt (o : Force.Preorder Γ w) (e : EqLogic.Expansion Γ w) : Force.Laws Γ w := by
  intro m Δ f j
  have t := o.map j
  have a : EqLogic.Expansion Δ (w.map f) := e.map j
  constructor
  · intro p
    exact pad (t.refl p) (by decide)
  · intro p q u
    exact pad (t.trans p q u) (by decide)
  · intro r b atom p q σ
    cases atom with
    | eq i k => exact pad (EqLogic.persist t a p q (σ i) (σ k)) (by decide)
    | mem i k => exact pad (memDownAt t p q (σ i) (σ k)) (by decide)
  · intro r b atom p σ
    cases atom with
    | eq i k => exact pad (EqLogic.regular t a (memberLaw t) p (σ i) (σ k)) (by decide)
    | mem i k => exact pad (memRegularAt t p (σ i) (σ k)) (by decide)

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

/-! # Negative transport using only the two signed readings and the ordinary setup -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T)
open SetArithmetic (rename two three)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (edgeF relationF dep_edge dep_relation dep_set carrierF regularF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {R : Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open Prepared Prepared.Bearing
open Measure.Pinned (linked atImages sourceSite targetSite)
open GraphKit.Orders (cutF)
open Atoms.Equation (Instances Sets)
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

theorem collectionAtHead (a : Instances Ω) : Instances (insert Ω) :=
  ⟨.tail _ (.tail _ a.inner), .tail _ (.tail _ a.middle), .tail _ (.tail _ a.outer)⟩

theorem earlyLaws (i : Force.extend α (head Ω) Γ) (col : Instances Ω)
    (car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) 0) (S : Fin n) :
    Force.Laws Γ (sourceSite α R S) := by
  have data := graphInputs (collectionAtHead col)
  have sets : Sets (setupTheory (insert Ω)) :=
    ⟨inputEquality _,inputPairing _,data.union,data.filter⟩
  intro m Δ f j
  exact Atoms.Equation.lawsAt (earlyPreorder i car desc S)
    (sets.expansionAt data.instances ((headClosed _).map i) _) j

private theorem linkedPush {E : Force.Site n} {e : Fin n} {u : HF.Formula (n+2)}
    (X : HF.Formula n) (a : Pf (linked Γ E e) u d) : Pf (linked (X :: Γ) E e) u d := by
  apply a.weaken
  intro v hv
  rcases List.mem_cons.mp hv with rfl | ht
  · exact List.mem_cons_self
  rcases List.mem_cons.mp ht with rfl | ht
  · exact .tail _ List.mem_cons_self
  exact .tail _ (.tail _ (.tail _ ht))

private theorem closeTwo {A B G : HF.Formula n} {h : Nat}
    (p : depth A ≤ 430) (q : depth B ≤ 430) (u : depth G ≤ 86+4*2^220)
    (r : T+48 ≤ h) (a : Pf Γ A T) (b : Pf Γ B (T+48))
    (z : Pf (B :: A :: Γ) G (h+122)) : Pf Γ G (h+128) := by
  apply (a.cut ((extra A b).cut z)).enlarge _ (by omega)
  simp only [price,K,depth]
  omega

/-- Discharge the two order descriptions once around the whole negative proof. -/
theorem backwardOfImages {k h l : Nat} {S x c : Fin n} {a : HF.Formula l} {σ τ : Fin l → Fin n}
    (i : Force.extend α (head Ω) Γ) (col : Instances Ω)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (Force.valid (targetSite α) x) T)
    (qp : Pf Γ (Force.edge (targetSite α) x (α 13)) T)
    (cut : Pf Γ (cutF x (α 9) c) 24)
    (sets : Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ (Force.N a)) k)
    (sm : depth a ≤ 2^220) (room : T+635 ≤ k) (cost : max (2^245+218) (k+185) + 7 ≤ h)
    (yes : Pf Γ (Force.tr (targetSite α) x τ a) h) :
    Pf Γ (Force.tr (sourceSite α R S) c σ a) (h+128) := by
  let A := Order.describes carrierF (α 3) (α 9)
  let B := Order.describes edgeF R (α 9)
  have car : Pf Γ A T := by
    have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
    rw [Line.rename_comp,SetArithmetic.two_map] at t
    exact t
  have j : Force.extend α (head Ω) (B :: A :: Γ) :=
    fun _ m => .tail _ (.tail _ (i _ m))
  have lws : Force.Laws (B :: A :: Γ) (sourceSite α R S) :=
    earlyLaws (R:=R) j col (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) S
  have use := backwardCut (R:=R) (S:=S) (x:=x) (c:=c) (σ:=σ) (τ:=τ) (a:=a)
    j (setupSite (collectionAtHead col)) lws (get List.mem_cons_self)
    (extra B (extra A vq)) (extra B (extra A qp)) (extra B (extra A cut))
    (linkedPush B (linkedPush A sets)) sm room cost (extra B (extra A yes))
  have p : depth A ≤ 430 := (depth_rename ..).le.trans
    (dep_set carrierF ((dep_relation 1 0 0).trans (by decide)))
  have q : depth B ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have u : depth (Force.tr (sourceSite α R S) c σ a) ≤ 86 + 4 * depth a :=
    Line.Ground.depth_bound a c (α 3) R S σ
  exact closeTwo p q (u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 sm) 86))
    (by omega) car desc use

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
