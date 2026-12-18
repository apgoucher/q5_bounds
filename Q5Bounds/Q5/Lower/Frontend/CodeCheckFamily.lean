import Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise
import Q5Bounds.Q5.Lower.Frontend.CodeNameChildSite

/-! # Numerical checks from the checked number set

Instantiate the four unused slots by the current number and open the
witnesses W and U in the extended site. The number belongs to W, so
U supplies a check by its second graph row. Any given check of that
number is active in U at every condition, by the empty alternative of
the tag formula. Child closure at the site then makes this check live.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force
open Prepared (telescope telescopeDepth openBlock shiftSlots)
open Order.Compose (Ground Inputs)
open private Atoms.extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms
open private NameChild.activeAt from Q5Bounds.Q5.Lower.Frontend.CodeNameChildSite
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {a y U W : Fin n} {Ω : List (HF.Formula 1)}

namespace Family

private def pair (w : Site n) : HF.Formula (n+2) :=
  andF (named (w.map (shiftSlots n 2)) 0) (andF (numbers 1) (checkAt 0 1))

private theorem renNumbers (f : Fin n → Fin m) (W : Fin n) :
    rename f (numbers W) = numbers (f W) := by
  simp only [numbers,rename,Line.rename_and,Line.rename_number]
  rfl

private theorem renFamily (f : Fin 16 → Fin n) :
    rename f family = telescope n 2 (pair (Atoms.site.map f)) := by
  simp only [family,telescope,Line.rename_ex,checked,Line.rename_and,renNumbers,renCheck,pair]
  rfl

private theorem atNumber {f : Fin 12 → Fin n}
    (F : Pf (Atoms.context Ω) family T) (i : Force.extend f (atSite Ω) Γ) (a : Fin n) :
    Pf Γ (telescope n 2 (pair (progressSite.map f))) T := by
  have h := carry (Atoms.extension i a a a a) F
  rw [renFamily] at h
  exact h

private theorem bound (w : Site n) : depth (telescope n 2 (pair w)) ≤ 1100 := by
  have m := numbersDepth (1 : Fin (n+2))
  have c := checkDepth (0 : Fin (n+2)) 1
  simp only [telescopeDepth,pair,depth_and,named,depth]
  omega

/-- The number premise has height 512. Inline its membership consequence
before applying a graph rule whose own membership input also has height 512. -/
private theorem useAt {q : HF.Formula n} (h : Pf Γ (telescope n 2 (pair w)) T)
    (na : Pf Γ (number a) 512) (sm : price q + 64 ≤ K)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ U W, Pf Δ (named (w.map f) U) 512 → Pf Δ (checkAt U W) 512 →
        Pf Δ (.mem (f a) W) 512 → Pf Δ (rename f q) (T+2^120)) :
    Pf Γ q J := by
  let s := shiftSlots n 2
  let A := pair w :: Γ.map (rename s)
  have i : Force.extend s Γ A := fun _ u => .tail _ (List.mem_map_of_mem u)
  have r := bound w
  have size : price (telescope n 2 (pair w)) + 64 ≤ K := by unfold price K; omega
  rw [telescopeDepth] at r
  have cap : price (pair w) ≤ K := by unfold price K; omega
  have inside : price (andF (numbers (1 : Fin (n+2))) (checkAt 0 1)) ≤ K := by
    rw [pair,depth_and] at r
    unfold price K
    omega
  have given : Pf A (pair w) 0 := get List.mem_cons_self
  have right := given.right cap
  have num := carry i na
  rw [Line.rename_number] at num
  have mem := ap (testNumber (right.left inside) (s a)).2 num
  let t := HF.Formula.mem (s a) 1
  have j : Force.extend s Γ (t :: A) := fun u hu => .tail _ (i u hu)
  have live := Order.extra t (given.left cap)
  have chk := Order.extra t (right.right inside)
  have b := body j 0 1 (pad live (by decide)) (pad chk (by decide)) (get List.mem_cons_self)
  exact pad (openBlock (m:=2) (u:=pair w) (v:=q) h (b.inlineProof mem) size sm) (by decide)

/-- Use the active child of the family at the slot a itself. No validity
assumption is necessary for the empty tag or for reading a child. -/
private theorem liveChild (k : Ground Γ) (site : Pf Γ (Prepared.siteAt w) 0)
    (pairing : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uq : CheckUnique.Small Γ) (live : Pf Γ (named w U) 512)
    (parent : Pf Γ (checkAt U W) 512) (mem : Pf Γ (.mem a W) 512)
    (ck : Pf Γ (checkAt y a) 512) : Pf Γ (named w y) (T+2^120) := by
  let t := child w a y U
  have act : Pf Γ t (T+1289) := Graph.realiseAt w a k.equality pairing zero uq parent mem ck
  have b := NameChild.activeAt (w:=w) (p:=a) (y:=y) (x:=U)
    (k.push t) (Order.extra t site) (Order.extra t live) (get List.mem_cons_self)
  exact pad (b.inlineProof act) (by decide)

end Family

theorem totalOfFamily (F : Pf (Atoms.context Ω) family T) : Total (atSite Ω) := by
  intro n Γ f i a na
  have sm : price (ex (checkAt 0 a.succ)) + 64 ≤ K := by
    have c := checkDepth 0 a.succ
    rw [price,depth_ex]
    unfold K
    omega
  refine Family.useAt (Family.atNumber F i a) na sm ?_
  intro m Δ g j U W _ parent mem
  rw [Line.rename_ex,renCheck]
  exact pad (familyChild parent mem) (by decide)

theorem liveOfFamily (F : Pf (Atoms.context Ω) family T) (h : Inputs Ω)
    (pair : Order.pairLaw 12 ∈ atSite Ω)
    (zero : Pf (atSite Ω) (ex (empty 0)) 512)
    (uq : CheckUnique.Small (atSite Ω)) : Live (atSite Ω) progressSite := by
  have k : Ground (Order.base 11 Ω) :=
    ⟨h.equality.atBase 11,Order.Compose.source h.meet,
      Order.Compose.levelsOf (Order.Compose.source h.levels)⟩
  have original : Pf (atSite Ω) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  intro n Γ f i a y na ck
  refine Family.useAt (Family.atNumber F i a) na (of_decide_eq_true rfl) ?_
  intro m Δ g j U W live parent mem
  have r := comp i j
  have site := carry r original
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at site
  have e : Pf Δ (ex (empty 0)) 512 := carry r zero
  exact Family.liveChild (w:=progressSite.map (g ∘ f)) ((k.push Prepare.site).map r)
    site (Graph.carryPair r pair) e (uq.map r) live parent mem (carryCheck j ck)

end Q5Bounds.Frontend.SetProof.Decide
end
