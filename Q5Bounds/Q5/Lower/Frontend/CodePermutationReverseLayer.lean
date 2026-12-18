import Q5Bounds.Q5.Lower.Frontend.CodePermutationParts

/-! # Reversal through four literal membership edges -/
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

namespace Reverse
open Line.Ground (inductionF progressiveF beforeF)
def reverseAt (G x : Fin n) : HF.Formula n :=
  .all ((entry G.succ x.succ 0).imp (entry G.succ 0 x.succ))

def symmetric (G : Fin n) : HF.Formula n := .all (reverseAt G.succ 0)

def layer : {r : Nat} → Nat → Fin r → Fin r → HF.Formula r
  | _, 0, G, x => reverseAt G x
  | _, j+1, G, x => andF (reverseAt G x)
      (.all ((HF.Formula.mem 0 x.succ).imp (layer j G.succ 0)))

def before (i : Nat) (G x : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 x.succ).imp (layer i G.succ 0))

def reverseTest : HF.Formula 2 := layer 4 1 0
def reverseAx : HF.Formula 0 := Foundation.close (inductionF reverseTest)

theorem renLayer (i : Nat) (f : Fin n → Fin m) :
    rename f (layer i G x) = layer i (f G) (f x) := by
  induction i generalizing n m with
  | zero => rfl
  | succ j ih =>
    rw [layer,Line.rename_and,rename,rename,ih]; rfl

theorem renBefore (i : Nat) (f : Fin n → Fin m) :
    rename f (before i G x) = before i (f G) (f x) := by
  rw [before,rename,rename,renLayer]; rfl

theorem depLayer (i : Nat) (G x : Fin n) : depth (layer i G x) = 26 + 5*i := by
  induction i generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [layer,depth_and,depth,depth,depth,ih]
    have h : depth (reverseAt G x) = 26 := rfl
    omega

theorem depBefore (i : Nat) (G x : Fin n) : depth (before i G x) = 28 + 5*i := by
  simp only [before,depth,depLayer]; omega

theorem register {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput reverseAx :: Ω) :=
  h.consClosed (Foundation.ordinary reverseTest (by decide)
    (by unfold reverseTest; rw [depLayer]; decide)) le_rfl le_rfl

variable {i : Nat}

theorem descend (s : i ≤ 4) (h : Pf Γ (before i G x) d) (m : Pf Γ (.mem v x) e) :
    Pf Γ (layer i G v) (max (d+2) e + 1) := by
  have k : price (before i G x) ≤ K := by rw [price,depBefore]; unfold K; omega
  have a := (h.allE v).enlarge (max_le le_rfl k) le_rfl
  rw [rename,renLayer] at a
  exact ap a m

theorem takeReverse (s : i ≤ 4) (h : Pf Γ (layer (i+1) G x) d) :
    Pf Γ (reverseAt G x) (d+24) := by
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
  | zero => exact takeReverse s h
  | succ i ih =>
    have u := takeReverse s h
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

theorem reverseUse (h : Pf Γ (reverseAt G x) d) (u : Pf Γ (entry G x y) e) :
    Pf Γ (entry G y x) (max d e+3) := by
  have p : Pf Γ ((entry G x y).imp (entry G y x)) (d+2) :=
    (h.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap p u) (by omega)

private theorem du (G x : Fin n) : depth (reverseAt G x) = 26 := rfl

private theorem de (G x y : Fin n) : depth (entry G x y) = 24 := rfl

def ReverseStep (Γ : List (HF.Formula n)) (G : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x y, Pf Δ (before 4 (f G) x) 0 → Pf Δ (entry (f G) x y) 512 →
      Pf Δ (entry (f G) y x) (2^204)

theorem closeReverse (h : ReverseStep Γ G) (law : Order.closed n reverseAx ∈ Γ) :
    Pf Γ (symmetric G) (2^205) := by
  let A := before 4 G.succ 0
  let D := A :: Γ.map (rename Fin.succ)
  let B := entry G.succ.succ 1 0
  let Q := B :: D.map (rename Fin.succ)
  have i := Order.added A Γ
  have j := Order.added B D
  have p : Pf D (before 4 G.succ 0) 0 := get List.mem_cons_self
  have u := carry j p
  rw [renBefore] at u
  have t : Pf Q (entry G.succ.succ 0 1) (2^204) := h (comp i j) 1 0 u (get List.mem_cons_self)
  have a : Pf D (reverseAt G.succ 0) (2^204+12) := by
    unfold Q B at t
    apply t.impI.allI.enlarge _ (by decide)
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
  have atG := Foundation.reopenAt (p:=inductionF reverseTest) (fun _ => G)
    (by rw [Line.Ground.depth_induction,reverseTest,depLayer]; decide) law
  simp only [inductionF,progressiveF,beforeF,reverseTest,rename,renLayer] at atG
  have r : Pf Γ (.all (layer 4 G.succ 0)) (2^204+43) := ap atG progress
  have k : price (.all (layer 4 G.succ 0)) ≤ K := by rw [price,depth,depLayer]; decide
  have w := takeReverse (i:=3) (by decide) (r.fresh.enlarge (max_le le_rfl k) le_rfl)
  apply w.allI.enlarge _ (by decide)
  simp only [price,depth,du,K]; omega

theorem descendParts {a : Nat} (s : a ≤ 2) (E : EqEnv Γ)
    (h : Pf Γ (layer (a+2) G z) (1024+d)) (o : Pf Γ (ordered x y z) 512) :
    Pf Γ (layer a G x) (1024+d+300) ∧ Pf Γ (layer a G y) (1024+d+300) := by
  have b : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ i j, Order.Parts Δ (f x) (f y) (f z) i j → Pf Δ (layer (a+1) (f G) j) (1024+d+108) := by
    intro m Δ f k i j q
    have r := carry k h
    rw [renLayer] at r
    exact pad (dropOne (i:=a+1) (by omega) r ((E.map k).rightMem q.outer)) (by omega)
  constructor
  · apply pad (byParts (Q:=layer a G x) o (by rw [depLayer]; omega) (e:=1024+d+140) ?_) (by omega)
    intro m Δ f k i j q
    rw [renLayer]
    exact pad (dropOne (i:=a) (by omega) (b k i j q) ((E.map k).leftMem q.both)) (by omega)
  · apply pad (byParts (Q:=layer a G y) o (by rw [depLayer]; omega) (e:=1024+d+140) ?_) (by omega)
    intro m Δ f k i j q
    rw [renLayer]
    exact pad (dropOne (i:=a) (by omega) (b k i j q) ((E.map k).rightMem q.both)) (by omega)
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
