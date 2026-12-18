import Q5Bounds.Q5.Lower.Frontend.CodePermutationBase

/-! # Comparing outputs through four literal membership edges -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

open Line.Ground (inductionF progressiveF beforeF)
def uniqueAt (G x : Fin n) : HF.Formula n :=
  .all (.all ((entry G.succ.succ x.succ.succ 1).imp
    ((entry G.succ.succ x.succ.succ 0).imp (.eq 1 0))))

def layer : {r : Nat} → Nat → Fin r → Fin r → HF.Formula r
  | _, 0, G, x => uniqueAt G x
  | _, j+1, G, x => andF (uniqueAt G x)
      (.all ((HF.Formula.mem 0 x.succ).imp (layer j G.succ 0)))

def before (i : Nat) (G x : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 x.succ).imp (layer i G.succ 0))

def uniqueTest : HF.Formula 2 := layer 4 1 0
def uniqueAx : HF.Formula 0 := Foundation.close (inductionF uniqueTest)

theorem renLayer (i : Nat) (f : Fin n → Fin m) :
    rename f (layer i G x) = layer i (f G) (f x) := by
  induction i generalizing n m with
  | zero => rfl
  | succ j ih =>
    rw [layer,Line.rename_and,rename,rename,ih]; rfl

theorem renBefore (i : Nat) (f : Fin n → Fin m) :
    rename f (before i G x) = before i (f G) (f x) := by
  rw [before,rename,rename,renLayer]; rfl

theorem depLayer (i : Nat) (G x : Fin n) : depth (layer i G x) = 28 + 5*i := by
  induction i generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [layer,depth_and,depth,depth,depth,ih]
    have h : depth (uniqueAt G x) = 28 := rfl
    omega

theorem depBefore (i : Nat) (G x : Fin n) : depth (before i G x) = 30 + 5*i := by
  simp only [before,depth,depLayer]; omega

theorem register {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput uniqueAx :: Ω) :=
  h.consClosed (Foundation.ordinary uniqueTest (by decide)
    (by unfold uniqueTest; rw [depLayer]; decide)) le_rfl le_rfl

variable {i : Nat}

theorem descend (s : i ≤ 4) (h : Pf Γ (before i G x) d) (m : Pf Γ (.mem v x) e) :
    Pf Γ (layer i G v) (max (d+2) e + 1) := by
  have k : price (before i G x) ≤ K := by rw [price,depBefore]; unfold K; omega
  have a := (h.allE v).enlarge (max_le le_rfl k) le_rfl
  rw [rename,renLayer] at a
  exact ap a m

theorem takeUnique (s : i ≤ 4) (h : Pf Γ (layer (i+1) G x) d) :
    Pf Γ (uniqueAt G x) (d+24) := by
  have k : price (layer (i+1) G x) ≤ K := by rw [price,depLayer]; unfold K; omega
  rw [layer] at h k
  exact h.left k

theorem dropOne (s : i ≤ 4) (h : Pf Γ (layer (i+1) G x) d) (m : Pf Γ (.mem v x) e) :
    Pf Γ (layer i G v) (max (d+26) e + 1) := by
  have k : price (layer (i+1) G x) ≤ K := by rw [price,depLayer]; unfold K; omega
  rw [layer] at h k
  exact descend s (h.right k) m

theorem thin (s : i ≤ 4) (h : Pf Γ (layer (i+1) G x) d) :
    Pf Γ (layer i G x) (d+24+i*64) := by
  induction i generalizing n d with
  | zero => exact takeUnique s h
  | succ i ih =>
    have u := takeUnique s h
    have j := Order.added (.mem 0 x.succ) Γ
    have p := carry j h
    rw [renLayer] at p
    have b := ih (by omega) (dropOne s p (v:=0) (get (d:=0) List.mem_cons_self))
    have c : Pf Γ (before i G x) (d+60+i*64) := by
      apply b.impI.allI.enlarge _ (by omega)
      simp only [K,price,depth,depLayer]; omega
    have k : price (layer (i+1) G x) ≤ K := by rw [price,depLayer]; unfold K; omega
    rw [layer] at k ⊢
    exact pad (u.andI c k) (by omega)

theorem uniqueUse (h : Pf Γ (uniqueAt G x) d) (u : Pf Γ (entry G x y) e)
    (v : Pf Γ (entry G x z) e) : Pf Γ (.eq y z) (max d e+6) := by
  have r : Pf Γ ((entry G x y).imp ((entry G x z).imp (.eq y z))) (d+4) :=
    by
      have k : price (uniqueAt G x) ≤ K := by
        change 136 ≤ K
        decide
      have p := (h.allE y).enlarge (max_le le_rfl k) le_rfl
      have r : depth (uniqueAt G x) = 28 := rfl
      unfold uniqueAt at r
      rw [depth] at r
      apply (p.allE z).enlarge (max_le le_rfl ?_) le_rfl
      rw [depth] at r
      rw [price,depth,depth_rename]; unfold K; omega
  exact pad (ap (ap r u) v) (by omega)

private theorem du (G x : Fin n) : depth (uniqueAt G x) = 28 := rfl

private theorem de (G x y : Fin n) : depth (entry G x y) = 24 := rfl

def UniqueStep (Γ : List (HF.Formula n)) (G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y z, Pf Δ (before 4 (f G) x) 0 → Pf Δ (entry (f G) x y) 512 →
      Pf Δ (entry (f G) x z) 512 → Pf Δ (.eq y z) (2^204)

theorem closeUnique (h : UniqueStep Γ G) (law : Order.closed n uniqueAx ∈ Γ) :
    Pf Γ (functional G) (2^205) := by
  let A := before 4 G.succ 0
  let D := A :: Γ.map (rename Fin.succ)
  let R := D.map (rename Fin.succ)
  let B := entry G.succ.succ.succ 2 0
  let C := entry G.succ.succ.succ 2 1
  let Q := B :: C :: R.map (rename Fin.succ)
  have i := Order.added A Γ
  have j : Force.extend Fin.succ D R := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ R Q := fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have p : Pf D (before 4 G.succ 0) 0 := get List.mem_cons_self
  have u := carry (comp j k) p
  rw [renBefore] at u
  have t : Pf Q (.eq 1 0) (2^204) := h (comp i (comp j k)) 2 1 0 u
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have a : Pf D (uniqueAt G.succ 0) (2^204+12) := by
    unfold Q R B C at t
    apply t.impI.impI.allI.allI.enlarge _ le_rfl
    simp only [price,depth,de,K]; omega
  have b : Pf D (before 3 G.succ 0) 300 := by
    have q := Order.added (.mem (0 : Fin (n+2)) 1) D
    have r := carry q p
    rw [renBefore] at r
    have g := thin (i:=3) (by decide) (descend (by decide) r (v:=0) (get (d:=0) List.mem_cons_self))
    apply g.impI.allI.enlarge _ (by decide)
    simp only [price,depth,depLayer,K]; omega
  have v : Pf D (layer 4 G.succ 0) (2^204+36) :=
    by
      have r : price (layer 4 G.succ 0) ≤ K := by rw [price,depLayer]; unfold K; omega
      exact pad (a.andI b r) (by decide)
  have progress : Pf Γ (.all (A.imp (layer 4 G.succ 0))) (2^204+42) :=
    by
      apply v.impI.allI.enlarge _ le_rfl
      simp only [A,price,depth,depLayer,depBefore,K]; omega
  have atG := Foundation.reopenAt (p:=inductionF uniqueTest) (fun _ => G)
    (by rw [Line.Ground.depth_induction,uniqueTest,depLayer]; decide) law
  simp only [inductionF,progressiveF,beforeF,uniqueTest,rename,renLayer] at atG
  have r : Pf Γ (.all (layer 4 G.succ 0)) (2^204+43) := ap atG progress
  have k : price (.all (layer 4 G.succ 0)) ≤ K := by rw [price,depth,depLayer]; decide
  have w := takeUnique (i:=3) (by decide) (r.fresh.enlarge (max_le le_rfl k) le_rfl)
  apply w.allI.enlarge _ (by decide)
  simp only [price,depth,du,K]; omega
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
