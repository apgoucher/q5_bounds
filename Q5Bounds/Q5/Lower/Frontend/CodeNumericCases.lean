import Q5Bounds.Q5.Lower.Frontend.CodeNumberCases
import Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren
import Q5Bounds.Q5.Lower.Frontend.CodeNumericCoverage

/-! # Opening the actual predecessor and its live check name -/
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

namespace Numericity
attribute [local irreducible] checkAt
open private Line.rename_number Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

structure CheckRules (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  eq : Order.EqEnv Γ
  data : Foundation.Data Γ w
  live : Live Γ w
  total : Total Γ
  realise : Realise Γ w
  unique : Unique Γ

theorem CheckRules.map (k : CheckRules Γ w) (i : Force.extend f Γ Δ) :
    CheckRules Δ (w.map f) :=
  ⟨k.eq.map i,k.data.map i,fun j => k.live (comp i j),fun j => k.total (comp i j),
    fun j => k.realise (comp i j),fun j => k.unique (comp i j)⟩

def FromPredecessor (Γ : List (HF.Formula n)) (w : Site n) (a x : Fin n) (u : HF.Formula n) :=
  ∀ {k} {Θ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Θ →
    ∀ b y, Pf Θ (.mem b (g a)) 512 → Pf Θ (number b) 512 →
      Pf Θ (checkAt y b) 512 → Pf Θ (named (w.map g) y) 512 →
      Extension Θ (w.map g) y (g x) → Pf Θ (rename g u) (2^249)

variable {u : HF.Formula n} {b : Fin n}

theorem FromPredecessor.map (h : FromPredecessor Γ w a x u) (i : Force.extend f Γ Δ) :
    FromPredecessor Δ (w.map f) (f a) (f x) (rename f u) := by
  intro k Θ g j b y mem num chk live step
  rw [Line.rename_comp]
  exact h (comp i j) b y mem num chk live step

private theorem atName (r : CheckRules Γ w) (h : FromPredecessor Γ w a x u)
    (size : depth u ≤ 5000) (chk : Pf Γ (checkAt x a) 512)
    (m : Pf Γ (.mem b a) 512) (num : Pf Γ (number b) 512)
    (s : Pf Γ (successor b a) 256) (cy : Pf Γ (checkAt y b) 512) :
    Pf Γ u (2^249+3) := by
  have c : Children Γ w := children r.eq w
  have step : Extension Γ w y x := extension r.eq r.data c r.realise r.unique cy chk s
  have live : Pf Γ (named w y) J := r.live (sameContext Γ) b y num cy
  have i := addContext Γ (named w y)
  have l : Pf (named w y :: Γ) (named w y) 512 := get List.mem_cons_self
  have sy : Extension (named w y :: Γ) w y x := Extension.map step i
  have yes : Pf (named w y :: Γ) (rename id u) (2^249) :=
    h i b y (Order.extra _ m) (Order.extra _ num) (Order.extra _ cy) l sy
  rw [renameId] at yes
  apply (live.cut yes).enlarge _ (by decide)
  simp only [price,depth,named,K]; omega

private theorem withPredecessor (r : CheckRules Γ w) (h : FromPredecessor Γ w a x u)
    (size : depth u ≤ 5000) (chk : Pf Γ (checkAt x a) 512)
    (m : Pf Γ (.mem b a) 512) (num : Pf Γ (number b) 512)
    (s : Pf Γ (successor b a) 256) : Pf Γ u (2^249+51) := by
  have t := r.total (sameContext Γ) b num
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=checkAt 0 b.succ)
  have nb := carry i num
  rw [Line.rename_number] at nb
  have y := atName (y:=0) (r.map i) (h.map i)
    ((depth_rename ..).le.trans size) (carryCheck i chk) (carry i m) nb (carrySucc i s)
    (get List.mem_cons_self)
  apply pad (t.exE (q:=u) y ?_ ?_) (by decide)
  · have c := checkDepth 0 b.succ
    simp only [price,depth_ex,K]; omega
  · unfold price K; omega

def part (b a : Fin n) := andF (.mem b a) (andF (number b) (successor b a))

theorem partDepth (b a : Fin n) : depth (part b a) ≤ 5000 := by
  have t : depth (number b) ≤ 1000 := of_decide_eq_true rfl
  have s : depth (successor b a) ≤ 1000 := of_decide_eq_true rfl
  simp only [part,depth_and,depth]; omega

private theorem hasPredecessor (r : CheckRules Γ w) (h : FromPredecessor Γ w a x u)
    (size : depth u ≤ 5000) (chk : Pf Γ (checkAt x a) 512)
    (g : Pf Γ (ex (part 0 a.succ)) (2^249+4)) : Pf Γ u (2^249+99) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=part 0 a.succ)
  have b : Pf (part 0 a.succ :: Γ.map (rename Fin.succ)) (part 0 a.succ) 0 :=
    get List.mem_cons_self
  have s := partDepth 0 a.succ
  have l := room (s.trans (by decide))
  have t := b.right l
  have v := partDepth 0 a.succ
  rw [part,depth_and] at v
  have j : price (andF (number 0) (successor 0 a.succ)) ≤ K := room (by omega)
  have z := withPredecessor (b:=0) (r.map i) (h.map i)
    ((depth_rename ..).le.trans size) (carryCheck i chk)
    (pad (b.left l) (by decide)) (pad (t.left j) (by decide)) (pad (t.right j) (by decide))
  apply pad (g.exE (q:=u) z ?_ ?_) (by decide)
  · rw [price,depth_ex]; unfold K; omega
  · unfold price K; omega

def Decompose (Γ : List (HF.Formula n)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ a, Pf Δ (number a) 512 → Pf Δ (orF (empty a) (ex (part 0 a.succ))) (2^248)

theorem fromGround (E : Order.EqEnv Γ) (S : NumberCases.Separate Γ)
    (seed : Pf Γ NumberCases.seed 0) : Decompose Γ := by
  intro m Δ f i a na
  have h : Pf Δ NumberCases.seed 0 := carry i seed
  exact pad (NumberCases.decompose (E.map i) (S.map i) h na) (by decide)

theorem CheckRules.cases (r : CheckRules Γ w) (d : Decompose Γ) : Cases Γ w := by
  intro m Δ f i a x na ck u size zero succ
  have D := d i a na
  let E := empty a :: N u :: Δ
  have j := addContext Δ (N u)
  have k := comp j (addContext (N u :: Δ) (empty a))
  have emp : Pf E (empty a) 256 := get List.mem_cons_self
  have ch : Children E (w.map f) := children (r.eq.map (comp i k)) _
  have z : EmptyAt E (w.map f) x := emptyCheck ch (carryCheck k ck) emp
  have y := zero k z
  rw [show id ∘ id = (id : Fin m → Fin m) from rfl,renameId] at y
  have no : Pf E (N u) 0 := get (.tail _ List.mem_cons_self)
  have nz : Pf (N u :: Δ) (N (empty a)) (2^249+3) :=
    (ap no y).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have g : Pf (N u :: Δ) (ex (part 0 a.succ)) (2^249+4) :=
    ap (D.weaken fun _ t => .tail (N u) t) nz
  have h : FromPredecessor Δ (w.map f) a x u := succ
  have h' : FromPredecessor (N u :: Δ) (w.map f) a x (rename id u) := h.map j
  rw [renameId] at h'
  have r' := r.map (comp i j)
  have ans := hasPredecessor r' h' size (Order.extra _ ck) g
  have block : Pf (N u :: Δ) (N u) 0 := get List.mem_cons_self
  have bad := ap block ans
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [price,depth,K]; omega

end Numericity

end Q5Bounds.Frontend.SetProof.Decide
end
