import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailLimit

/-! # Bounded universal checks in the two comparison scanners

Each group of variables is passed to a proof in the extended context.
The same expansion can then be used at different initial stages.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P E)
open MatrixEval.RejectPath
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Strong (Pf K get pad)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {t : Stage B m} {f : Fin m → Fin n} {L : Fin n}
  {p q : P}

theorem Limit.map {r : Nat} (h : t.Limit f L) (g : Fin n → Fin r) :
    t.Limit (g ∘ f) (g L) := by
  obtain ⟨i,a,rfl⟩ := h
  exact ⟨i,a,rfl⟩

theorem bounded {j : Nat} (lim : t.Limit f L)
    (run : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ x, Small Δ (g L) x 0 →
        Fits Δ ((t.push j).view (Fin.cases x (g ∘ f)) p) d) :
    Fits Γ (t.view f (.all j p)) (d+8) := by
  apply check lim
  have e := Force.comp (Strong.bind Γ (number 0)) (Force.addContext _ (Probe.ltAt 0 L.succ))
  exact run e 0 ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩

def two (t : Stage B m) (i j : Nat) := (t.push i).push j

def args2 (f : Fin m → Fin n) (x y : Fin n) : Fin (m+2) → Fin n :=
  Fin.cases y (Fin.cases x f)

private theorem onHead {r : Nat} (g : Fin n → Fin r) (x : Fin n) (f : Fin m → Fin n) :
    g ∘ Fin.cases x f = Fin.cases (g x) (g ∘ f) :=
  funext (Fin.cases rfl (fun _ => rfl))

theorem args2Map {r : Nat} (g : Fin n → Fin r) (x y : Fin n) (f : Fin m → Fin n) :
    g ∘ args2 f x y = args2 (g ∘ f) (g x) (g y) := by
  unfold args2
  rw [onHead,onHead]

theorem twice {i j : Nat} (lim : t.Limit f L)
    (run : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ x y, Small Δ (g L) x 0 → Small Δ (g L) y 0 →
        Fits Δ ((t.two i j).view (args2 (g ∘ f) x y) p) d) :
    Fits Γ (t.view f (.all i (.all j p))) (d+16) := by
  refine bounded (d:=d+8) lim ?_
  intro r Δ g a x hx
  refine bounded (d:=d) ((lim.map g).push x i) ?_
  intro s Θ k b y hy
  rw [onHead]
  exact run (Force.comp a b) (k x) y (hx.map b) hy

def four (t : Stage B m) := (t.two 16 17).two 18 19
def args4 (f : Fin m → Fin n) (a b x y : Fin n) :=
  args2 (args2 f a b) x y

def loop4 (p : P) : P := .all 16 (.all 17 (.all 18 (.all 19 p)))

theorem fourChecks (lim : t.Limit f L)
    (run : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ a b x y,
      Small Δ (g L) a 0 → Small Δ (g L) b 0 → Small Δ (g L) x 0 → Small Δ (g L) y 0 →
        Fits Δ (t.four.view (args4 (g ∘ f) a b x y) p) d) :
    Fits Γ (t.view f (loop4 p)) (d+32) := by
  refine twice (d:=d+16) lim ?_
  intro r Δ g u a b ha hb
  refine twice (d:=d) (t:=t.two 16 17) (f:=args2 (g ∘ f) a b)
    (((lim.map g).push a 16).push b 17) ?_
  intro s Θ k v x y hx hy
  rw [args2Map]
  exact run (Force.comp u v) (k a) (k b) x y (ha.map v) (hb.map v) hx hy

def six (t : Stage B m) := (t.push 15).four.push 20
def args6 (f : Fin m → Fin n) (h a b x y k : Fin n) : Fin (m+6) → Fin n :=
  Fin.cases k (args4 (Fin.cases h f) a b x y)
def loop6 (p : P) : P := .all 15 (loop4 (.all 20 p))

theorem sixChecks (lim : t.Limit f L)
    (run : ∀ {r : Nat} {Δ : List (HF.Formula r)} {g : Fin n → Fin r},
      Force.extend g Γ Δ → ∀ h a b x y k,
      Small Δ (g L) h 0 → Small Δ (g L) a 0 → Small Δ (g L) b 0 →
      Small Δ (g L) x 0 → Small Δ (g L) y 0 → Small Δ (g L) k 0 →
        Fits Δ (t.six.view (args6 (g ∘ f) h a b x y k) p) d) :
    Fits Γ (t.view f (loop6 p)) (d+48) := by
  refine bounded (d:=d+40) lim ?_
  intro r Δ g u h hh
  refine fourChecks (d:=d+8) ((lim.map g).push h 15) ?_
  intro s Θ l v a b x y ha hb hx hy
  rw [onHead]
  have hl := ((lim.map (l ∘ g)).push (l h) 15)
  refine bounded (d:=d) (t:=(t.push 15).four)
    (L:=l (g L)) (f:=args4 (Fin.cases (motive:=fun _ => Fin s) (l h) ((l ∘ g) ∘ f)) a b x y)
    ((((hl.push a 16).push b 17).push x 18).push y 19) ?_
  intro w Ξ j i k hk
  unfold args4
  rw [args2Map,args2Map,onHead]
  exact run (Force.comp (Force.comp u v) i) (j (l h)) (j a) (j b) (j x) (j y) k
    ((hh.map v).map i) (ha.map i) (hb.map i) (hx.map i) (hy.map i) hk

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Stage
end
