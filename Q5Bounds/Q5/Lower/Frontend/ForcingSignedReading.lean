import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinAction
import Q5Bounds.Choice.Relativize
import Q5Bounds.Q5.Lower.GraphReading

/-! # Relating a compiled table query to the original forcing translation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

/-- Both implications, with one depth bound for use at the next connective. -/
structure Reading (Γ : List (HF.Formula n)) (u v : HF.Formula n) (k h : Nat) : Prop where
  left : depth u ≤ k
  right : depth v ≤ k
  read : Pf Γ (u.imp v) h
  write : Pf Γ (v.imp u) h

namespace Reading

theorem grow {b d : Nat} (x : Reading Γ u v k h) (l : k ≤ b) (r : h ≤ d) :
    Reading Γ u v b d :=
  ⟨x.left.trans l,x.right.trans l,Force.pad x.read r,Force.pad x.write r⟩

private theorem contra (x : Pf Γ (v.imp u) h) (y : Pf Γ (a.imp b) h)
    (p : depth u ≤ 2^240) (q : depth v ≤ 2^240) (r : depth a ≤ 2^240)
    (s : depth b ≤ 2^240) : Pf Γ ((u.imp a).imp (v.imp b)) (h+7) := by
  let Ξ := v :: u.imp a :: Γ
  have i : ∀ z ∈ Γ, z ∈ Ξ := fun _ l => .tail _ (.tail _ l)
  have g : Pf Ξ (u.imp a) 0 := get (.tail _ List.mem_cons_self)
  have t : Pf Ξ v 0 := get List.mem_cons_self
  have z := Force.ap (y.weaken i) (Force.ap g (Force.ap (x.weaken i) t))
  apply z.impI.impI.enlarge
  · simp only [price,K,depth]; omega
  · omega

theorem imp (x : Reading Γ u v k h) (y : Reading Γ a b k h) (sm : k ≤ 2^240) :
    Reading Γ (u.imp a) (v.imp b) (k+1) (h+7) :=
  ⟨Nat.succ_le_succ (max_le x.left y.left),Nat.succ_le_succ (max_le x.right y.right),
    contra x.write y.read (x.left.trans sm) (x.right.trans sm) (y.left.trans sm)
      (y.right.trans sm),
    contra x.read y.write (x.right.trans sm) (x.left.trans sm) (y.right.trans sm)
      (y.left.trans sm)⟩

/-- The usual quantifier in forcing is already bounded. Add the outer
room guard using containment, in a context with the original guard. -/
theorem guarded {P Q A B : HF.Formula (n+1)}
    (x : Reading (P :: Γ.map (rename Fin.succ)) A B k h)
    (room : Pf (P :: Γ.map (rename Fin.succ)) Q h) (sp : depth P = 0)
    (sq : depth Q = 0) (sm : k ≤ 2^240) :
    Reading Γ (.all (P.imp A)) (.all (Q.imp (P.imp B))) (k+3) (h+16) := by
  have sa := x.left
  have sb := x.right
  refine ⟨by simp only [depth,sp]; omega, by simp only [depth,sq,sp]; omega, ?_, ?_⟩
  · let H := HF.Formula.all (P.imp A)
    let Ξ := P :: Q :: (H :: Γ).map (rename Fin.succ)
    have t : Pf (H :: Γ) H 0 := get List.mem_cons_self
    have b : Pf Ξ (P.imp A) 2 := by
      apply (t.fresh.weaken (Θ:=Ξ) (fun _ j => .tail _ (.tail _ j))).enlarge _ le_rfl
      simp only [price,K,depth,sp]; omega
    have w : Pf Ξ (A.imp B) h := x.read.weaken (by
      intro u i
      rcases List.mem_cons.mp i with rfl|i
      · exact List.mem_cons_self
      exact .tail _ (.tail _ (.tail _ i)))
    have t := Force.ap w (Force.ap b (get (d:=0) List.mem_cons_self))
    apply t.impI.impI.allI.impI.enlarge
    · simp only [price,K,depth,H,sp,sq]; omega
    · omega
  · let H := HF.Formula.all (Q.imp (P.imp B))
    let Ξ := P :: (H :: Γ).map (rename Fin.succ)
    have j : ∀ u ∈ P :: Γ.map (rename Fin.succ), u ∈ Ξ := by
      intro u i
      rcases List.mem_cons.mp i with rfl|i
      · exact List.mem_cons_self
      exact .tail _ (.tail _ i)
    have t : Pf (H :: Γ) H 0 := get List.mem_cons_self
    have b : Pf Ξ (Q.imp (P.imp B)) 2 := by
      apply (t.fresh.weaken (Θ:=Ξ) (fun _ l => .tail _ l)).enlarge _ le_rfl
      simp only [price,K,depth,sp,sq]; omega
    have t := Force.ap (x.write.weaken j) (Force.ap (Force.ap b (room.weaken j)) (get (d:=0) List.mem_cons_self))
    apply t.impI.allI.impI.enlarge
    · simp only [price,K,depth,H,sp,sq]; omega
    · omega

end Reading

open GraphKit.Table (hasF)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer

def query : {r : Nat} → HF.Formula r → {n : Nat} → Site n →
    Fin n → Fin n → Fin n → Fin n → (Fin r → Fin n) → HF.Formula n
  | _, .bot, _, _, _, _, _, _, _ => .bot
  | _, .eq i j, _, _, U, X, _, p, σ => rel (hasF X p (σ i) (σ j)) U id
  | _, .mem i j, _, _, U, _, Y, p, σ => rel (hasF Y p (σ i) (σ j)) U id
  | _, .imp a b, _, E, U, X, Y, p, σ =>
    .all (.imp (.mem 0 U.succ) (.imp (.mem 0 E.carrier.succ)
      (.imp (rel (entry E.order.succ 0 p.succ) U.succ id)
        (.imp (query a (E.map Fin.succ) U.succ X.succ Y.succ 0 (Fin.succ ∘ σ))
          (query b (E.map Fin.succ) U.succ X.succ Y.succ 0 (Fin.succ ∘ σ))))))
  | _, .all a, _, E, U, X, Y, p, σ =>
    .all (.imp (.mem 0 U.succ) (.imp (.mem 0 E.names.succ)
      (query a (E.map Fin.succ) U.succ X.succ Y.succ p.succ (Fin.cases 0 (Fin.succ ∘ σ)))))

private theorem compileAt (a : HF.Formula r) (U : Fin n) (ρ : Fin m → Fin n)
    (p c d s x y : Fin m) (σ : Fin r → Fin m) :
    rel (GraphKit.Table.compile a p c d s x y σ) U ρ =
      query a ⟨ρ c,ρ d,ρ s⟩ U (ρ x) (ρ y) (ρ p) (ρ ∘ σ) := by
  induction a generalizing n m with
  | bot | eq | mem => rfl
  | imp a b i j =>
    rw [GraphKit.Table.compile,rel,rel,rel,rel,rel,i,j,query]
    rfl
  | all a i =>
    rw [GraphKit.Table.compile,rel,rel,i,query]
    have e : Fin.cases 0 (Fin.succ ∘ ρ) ∘ Fin.cases 0 (Fin.succ ∘ σ) =
        Fin.cases 0 (Fin.succ ∘ (ρ ∘ σ)) := funext (Fin.cases rfl fun _ => rfl)
    rw [e]
    rfl

def args (E : Site n) (X Y p : Fin n) (σ : Fin r → Fin n) : Fin (r+6) → Fin n :=
  Fin.cases p (Fin.cases E.carrier (Fin.cases E.order (Fin.cases E.names
    (Fin.cases X (Fin.cases Y σ)))))

theorem atRun (a : HF.Formula r) (σ : Fin r → Fin n) :
    rel (GraphKit.Table.run a) U (args E X Y p σ) = query a E U X Y p σ := by
  rw [GraphKit.Table.run,compileAt]
  rfl

/-- The only input deductions used in the conversion are three ordinary
atomic readings, and inclusion of both guard sets in the room. -/
structure Basis (Γ : List (HF.Formula n)) (E : Site n) (U X Y : Fin n) (h : Nat) : Prop where
  condition (p : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (.mem p U) h
  name (p : Fin n) : Pf Γ (named E p) (T+709) → Pf Γ (.mem p U) h
  order (p q : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (valid E q) (T+709) →
    Reading Γ (edge E q p) (rel (entry E.order q p) U id) 128 h
  equal (p x y : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (named E x) (T+709) → Pf Γ (named E y) (T+709) →
    Reading Γ (tr E p (two x y) (.eq 0 1)) (rel (hasF X p x y) U id) 128 h
  member (p x y : Fin n) : Pf Γ (valid E p) (T+709) → Pf Γ (named E x) (T+709) → Pf Γ (named E y) (T+709) →
    Reading Γ (tr E p (two x y) (.mem 0 1)) (rel (hasF Y p x y) U id) 128 h

def Room (Γ : List (HF.Formula n)) (E : Site n) (U X Y : Fin n) (h : Nat) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Basis Δ (E.map f) (f U) (f X) (f Y) h

theorem Room.map {f : Fin n → Fin m} (b : Room Γ E U X Y h) (i : Force.extend f Γ Δ) :
    Room Δ (E.map f) (f U) (f X) (f Y) h :=
  fun j => b (Force.comp i j)

theorem readQuery (paid : 2 ≤ h) (a : HF.Formula r) (s : depth a ≤ 2^220+1) (σ : Fin r → Fin n)
    (g : Room Γ E U X Y h) (hp : Pf Γ (valid E p) (T+709))
    (hs : ∀ i, Pf Γ (named E (σ i)) (T+709)) :
    Reading Γ (tr E p σ a) (query a E U X Y p σ) (128+5*depth a) (h+30*depth a) := by
  induction a generalizing n with
  | bot =>
    have z : Pf Γ (HF.Formula.imp .bot .bot) h := by
      have u : Pf (.bot :: Γ) .bot 0 := get List.mem_cons_self
      exact u.impI.enlarge (of_decide_eq_true rfl) (by omega)
    exact ⟨Nat.zero_le _,Nat.zero_le _,z,z⟩
  | eq i j =>
    rw [query,depth]
    exact (g (Force.sameContext Γ)).equal p (σ i) (σ j) hp (hs i) (hs j)
  | mem i j =>
    rw [query,depth]
    exact (g (Force.sameContext Γ)).member p (σ i) (σ j) hp (hs i) (hs j)
  | imp a b i j =>
    let P := HF.Formula.mem 0 E.carrier.succ
    let Γ' := P :: Γ.map (rename Fin.succ)
    have l := Order.added P Γ
    have hp' : Pf Γ' (valid (E.map Fin.succ) 0) (T+709) := get List.mem_cons_self
    have hs' (z) : Pf Γ' (named (E.map Fin.succ) ((Fin.succ ∘ σ) z)) (T+709) :=
      carry l (hs z)
    have g' : Room Γ' (E.map Fin.succ) U.succ X.succ Y.succ h := g.map l
    let D := max (depth a) (depth b)
    rw [depth] at s
    have t := i (by omega) (Fin.succ ∘ σ) g' hp' hs'
    have u := j (by omega) (Fin.succ ∘ σ) g' hp' hs'
    have k : 128+5*D+1 ≤ 2^240 := by unfold D; omega
    have m := Reading.imp (k:=128+5*D) (h:=h+30*D)
      (t.grow (by unfold D; omega) (by unfold D; omega))
      (u.grow (by unfold D; omega) (by unfold D; omega)) (by omega)
    have w := (g l).order p.succ 0 (Force.carryValid l hp) hp'
    have z := Reading.imp (k:=128+5*D+1) (h:=h+30*D+7) (w.grow (by omega) (by omega)) m k
    have v := Reading.guarded (P:=P) (Γ:=Γ) z
      (Force.pad ((g l).condition 0 hp') (by omega)) rfl rfl (by omega)
    rw [query, tr, Restricted.translate]
    simp only [depth]
    exact v.grow (by unfold D; omega) (by unfold D; omega)
  | all a i =>
    let P := HF.Formula.mem 0 E.names.succ
    let Γ' := P :: Γ.map (rename Fin.succ)
    have l := Order.added P Γ
    have hp' := Force.carryValid l hp
    have hs' (z) : Pf Γ' (named (E.map Fin.succ) (Fin.cases 0 (Fin.succ ∘ σ) z)) (T+709) :=
      by
      cases z using Fin.cases with
      | zero => exact get List.mem_cons_self
      | succ t => exact carry l (hs t)
    have g' : Room Γ' (E.map Fin.succ) U.succ X.succ Y.succ h := g.map l
    rw [depth] at s
    have u := i (by omega) (Fin.cases 0 (Fin.succ ∘ σ)) g' hp' hs'
    have v := Reading.guarded (P:=P) (Γ:=Γ) u
      (Force.pad ((g l).name 0 (get List.mem_cons_self)) (by omega)) rfl rfl (by omega)
    rw [query, tr, Restricted.translate]
    simp only [depth]
    exact v.grow (by omega) (by omega)

theorem readRun (paid : 2 ≤ h) (a : HF.Formula r) (s : depth a ≤ 2^220+1) (σ : Fin r → Fin n)
    (g : Room Γ E U X Y h) (hp : Pf Γ (valid E p) (T+709))
    (hs : ∀ i, Pf Γ (named E (σ i)) (T+709)) :
    Reading Γ (tr E p σ a) (rel (GraphKit.Table.run a) U (args E X Y p σ)) (128+5*depth a) (h+30*depth a) := by
  rw [atRun]
  exact readQuery paid a s σ g hp hs

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
