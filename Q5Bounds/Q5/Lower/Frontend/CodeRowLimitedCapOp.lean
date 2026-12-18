import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCapOrder
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedNest

/-! # A common polynomial guard for all three operations

The same eight witnesses bound a sum, a product, and a pair. For a
large conclusion use the polynomial witness rule with target falsum.
This keeps the original elimination independent of the graph depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf pad get extra)
open Values (carry num)
open GraphKit (depth depth_rename depth_ex depth_and)
open SetArithmetic (rename Slots)
open MP.Witness.Reach (Base)
open Cap (mapped mappedSize liftGraph polynomial)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open Search.Reflection (valueAt)
open private Search.Reflection.move Search.Reflection.reindex
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_pair Line.rename_comp Line.rename_prod Line.rename_plus
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {B : SortContext sig} {s : Slots B [] n} {a b : Arg B}
  {x y z X Y xx yy xy p q u r c : Fin n}

open MatrixEval (Op)
open MatrixEval.Limited (cap)
namespace Calc
def equation : Op → Fin n → Fin n → Fin n → HF.Formula n
  | .add => plus
  | .mul => prodF
  | .pair => pairF

end Calc

namespace Cap.Scan
open Calc (equation)
variable {T : HF.Formula n} {o : Op}

private theorem longRows (A : Values.Data Γ) (nx : Pf Γ (number X) 512) (ny : Pf Γ (number Y) 512)
    (sm : depth T ≤ 12340)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {xx yy xy p u q r c : Fin m}, Pf Δ (prodF (f X) (f X) xx) 24 →
      Pf Δ (prodF (f Y) (f Y) yy) 24 → Pf Δ (prodF (f X) (f Y) xy) 24 →
      Pf Δ (plus xx yy p) 24 → Pf Δ (plus (f X) (f Y) u) 24 → Pf Δ (plus xy u q) 24 →
      Pf Δ (plus p q r) 24 → Pf Δ (successor r c) 24 → Pf Δ (number c) 512 → Pf Δ (rename f T) d) :
    Pf Γ T (d+24011) := by
  let N := T.imp .bot
  have i := Force.addContext Γ N
  have no : Pf (N::Γ) N 0 := get List.mem_cons_self
  have bad : Pf (N::Γ) .bot (d+1+24000) := by
    refine rows (d:=d+1) (A.map i) (extra N nx) (extra N ny) (of_decide_eq_true rfl) ?_
    intro m Δ f j xx yy xy p u q r c x₂ y₂ xy' p' u' q' r' c' nc
    have hit := use (Force.comp i j) x₂ y₂ xy' p' u' q' r' c' nc
    have deny := carry j no
    rw [show N = T.imp .bot from rfl,rename,rename] at deny
    exact AddSeed.ap deny hit
  apply bad.impI.classical.enlarge
  · simp only [price,N,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
    omega
  · omega

private theorem inCap (A : Base Γ) (nx : Pf Γ (number x) 512)
    (h : Pf Γ (equation o x y z) 0)
    (nX : Pf Γ (number X) 512) (nY : Pf Γ (number Y) 512)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (x₂ : Pf Γ (prodF X X xx) 24) (y₂ : Pf Γ (prodF Y Y yy) 24)
    (xy' : Pf Γ (prodF X Y xy) 24) (p' : Pf Γ (plus xx yy p) 24)
    (u' : Pf Γ (plus X Y u) 24) (q' : Pf Γ (plus xy u q) 24)
    (r' : Pf Γ (plus p q r) 24) (c' : Pf Γ (successor r c) 24) :
    Pf Γ (.mem z c) (2^227+24) := by
  cases o with
  | add => exact pad (ArithmeticOp.below (F:=symbols.add) (.inl rfl)
      A nx nX nY lx ly h xy' u' q' r' c') (by decide)
  | mul => exact pad (ArithmeticOp.below (F:=symbols.mul) (.inr rfl)
      A nx nX nY lx ly h xy' u' q' r' c') (by decide)
  | pair =>
    let list := [prodF X X xx, prodF Y Y yy, plus xx yy p, plus p q r, successor r c]
    have e : Force.extend id Γ (list ++ Γ) :=
      fun u hu => List.mem_append_right _ (Force.sameContext Γ u hu)
    have row (j : Fin 5) : Pf (list ++ Γ) (list.get j) 0 :=
      get (List.mem_append_left Γ (List.get_mem list j))
    have pair : Pf (list ++ Γ) (pairF x y z) 0 := h.weaken fun _ t => List.mem_append_right _ t
    have use := capPair (X:=X) (Y:=Y) (xx:=xx) (yy:=yy)
      (p:=p) (q:=q) (r:=r) (c:=c) (A.map e) pair
      (carry e lx) (carry e ly) (row 0) (row 1) (row 2) (row 3) (row 4)
    refine pad (use.supplyAll (e:=24) le_rfl ?_) (by omega)
    simp only [list,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨x₂,y₂,p',r',c',fun _ h => get h⟩

private theorem transfer {f : Fin n → Fin m} (i : Force.extend f Γ Δ)
    (p : Pf Γ (equation o x y z) d) : Pf Δ (equation o (f x) (f y) (f z)) d := by
  have h := carry i p
  cases o <;> simp only [equation,Line.rename_pair,Line.rename_plus,Line.rename_prod] at h ⊢ <;>
    exact h

private theorem combined (A : Base Γ) (nx : Pf Γ (number x) 512)
    (nz : Pf Γ (number z) 512) (eq : Pf Γ (equation o x y z) 0)
    (nX : Pf Γ (number X) 512) (nY : Pf Γ (number Y) 512)
    (lx : Pf Γ (.mem x X) 0) (ly : Pf Γ (.mem y Y) 0)
    (g : Pf Γ (valueAt s X a) d) (h : Pf Γ (valueAt s Y b) d)
    (sm : depth (valueAt s.up 0 (cap a b)) ≤ 12328) :
    Pf Γ (ltGraph z (valueAt s.up 0 (cap a b))) (d+2^228+24011) := by
  refine longRows (d:=d+2^228) A.facts.data nX nY (ltGraphSize z sm) ?_
  intro m Δ f j xx yy xy p u q r c x₂ y₂ xy' p' u' q' r' c' nc
  rw [ltGraphMap,mapped]
  have lt := inCap (A.map j) (num j nx) (transfer j eq) (num j nX) (num j nY)
    (carry j lx) (carry j ly) x₂ y₂ xy' p' u' q' r' c'
  have w := polynomial (liftGraph j g) (liftGraph j h) x₂ y₂ xy' p' u' q' r' c'
  exact pad (prepareGuard (A.facts.map j) w (num j nz) nc lt (by rw [mappedSize]; exact sm)) (by omega)

theorem nodeGuard (A : Base Γ) (nx : Pf Γ (number x) 512)
    (nz : Pf Γ (number z) 512) (eq : Pf Γ (equation o x y z) 0)
    (l : Pf Γ (ltGraph x (valueAt s.up 0 a)) d) (r : Pf Γ (ltGraph y (valueAt s.up 0 b)) e)
    (sa : depth (valueAt s.up 0 a) ≤ 12328) (sb : depth (valueAt s.up 0 b) ≤ 12328)
    (sm : depth (valueAt s.up 0 (cap a b)) ≤ 12328) :
    Pf Γ (ltGraph z (valueAt s.up 0 (cap a b))) (max (max d e) (2^228)+160000) := by
  let T := ltGraph z (valueAt s.up 0 (cap a b))
  have st : depth T ≤ 12340 := ltGraphSize z sm
  refine pad (readLt (e:=max e (2^228+24035)+67000) A l sa st ?_) (by omega)
  intro m Δ f i X nX lx a'
  have h := carry i r
  rw [ltGraphMap,mapped] at h
  refine pad (readLt (T:=rename f T) (e:=24+2^228+24011) (A.map i) h
    (by rw [mappedSize]; exact sb) (by rw [depth_rename]; exact st) ?_) (by omega)
  intro m' Θ g j Y nY ly b'
  have k := Force.comp i j
  have lx' : Pf Θ (.mem (g (f x)) (g X)) 0 := carry j lx
  unfold T
  rw [Line.rename_comp,ltGraphMap,mapped]
  exact combined (A.map k) (num k nx) (num k nz) (transfer k eq) (num j nX) nY
    lx' ly (liftGraph j a') b' (by rw [mappedSize]; exact sm)

end Cap.Scan
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
