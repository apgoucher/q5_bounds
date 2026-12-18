import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulusOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportLt

/-! # The report's bounded quotient at a marked point

The report writes D = q * modulus + 1. The reach proof records
modulus * q = v. When D is the successor of v, opening the modulus
reveals its positive last factor and so the old quotient fits below
the chosen search limit. Both directions retain the entire modulus
graph, with its original address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (modulus modulusMap)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_prod Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {a l i s M u z q v D L : Fin n}
open AddSeed (Pf pad extra get)
open Values (fit room)
open MP.Witness.Reach.Pure (openModulus)

/-- The quotient is already fixed when the modulus is supplied. -/
def result (a M v q : Fin n) :=
  ex (andF (modulus a.succ M.succ 0) (prodF q.succ 0 v.succ))

def row (a M v L : Fin n) :=
  ex (andF (number 0) (andF (Probe.ltAt 0 L.succ) (result a.succ M.succ v.succ 0)))

theorem resultMap (f : Fin n → Fin m) (a M v q : Fin n) :
    rename f (result a M v q) = result (f a) (f M) (f v) (f q) := by
  rw [result,Line.rename_ex,Line.rename_and,modulusMap,Line.rename_prod]
  rfl

theorem rowMap (f : Fin n → Fin m) (a M v L : Fin n) :
    rename f (row a M v L) = row (f a) (f M) (f v) (f L) := by
  rw [row,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and,
    Probe.ltAtMap,resultMap]
  rfl

theorem modulusSize (a M u : Fin n) : depth (modulus a M u) ≤ 500 := by
  have h := depth_rename (three a M u) (modulus 0 1 2)
  rw [modulusMap] at h
  exact h.le.trans (by decide +kernel)

theorem resultSize (a M v q : Fin n) : depth (result a M v q) ≤ 550 := by
  have s := modulusSize a.succ M.succ 0
  rw [result,depth_ex,depth_and,Unpair.prodDepth]
  omega

theorem rowSize (a M v L : Fin n) : depth (row a M v L) ≤ 600 := by
  have r := resultSize a.succ M.succ v.succ 0
  have l := Probe.ltSize 0 L.succ
  rw [row,depth_ex,depth_and,AddAdvance.numDepth,depth_and]
  omega

theorem give (h : Pf Γ (modulus a M u) 0)
    (pr : Pf Γ (prodF q u v) (2^220)) : Pf Γ (result a M v q) (2^220+36) := by
  refine Deriv.exI u ?_ (fit ((resultSize ..).trans (by decide)))
  rw [Line.rename_and,modulusMap,Line.rename_prod]
  exact h.andI pr (fit (by
    rw [depth_and,Unpair.prodDepth]
    have t := modulusSize a M u
    change max (depth (modulus a M u)) _ + _ ≤ _
    omega))

private theorem within (A : Base Γ) (nq : Pf Γ (number q) 512)
    (nl : Pf Γ (number L) 512) (s : Pf Γ (.mem q L) (2^221)) :
    Pf Γ (Probe.ltAt q L) (2^222) := by
  let H := HF.Formula.mem q L
  have x := Probe.ltFrom (A.map (Force.addContext Γ H)).facts
    (extra H nq) (extra H nl) (get List.mem_cons_self)
  exact pad (x.inlineProof s) (by decide)

private theorem put (nq : Pf Γ (number q) 512) (s : Pf Γ (Probe.ltAt q L) (2^222))
    (eq : Pf Γ (result a M v q) (2^220+36)) :
    Pf Γ (row a M v L) (2^222+60) := by
  have k : Build Γ (row a M v L) AddSeed.K (2^222+60) := by
    apply Build.one (d:=2^222+48) q
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Probe.ltAtMap,resultMap]
    exact (done nq).and ((done s).and (done eq))
  exact k (fit ((rowSize ..).trans (by decide)))

/-- Extract the bounded witness from the actual modulus and product
certificates, with no choice of a new quotient. -/
theorem bounded (A : Base Γ) (h : Pf Γ (modulus a M u) 0)
    (pr : Pf Γ (prodF u q v) 0) (nq : Pf Γ (number q) 512)
    (nd : Pf Γ (number D) 512) (nl : Pf Γ (number L) 512)
    (sv : Pf Γ (successor v D) 48) (dl : Pf Γ (.mem D L) 48) :
    Pf Γ (row a M v L) (2^223) := by
  refine pad (openModulus (Q:=row a M v L) (d:=2^222+60) A h
    ((rowSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f j i s z _ mod
  rw [rowMap]
  have pp := Unpair.prodMap j pr
  have nm := MP.Ring.input pp
  have nz := Commutative.mulNumber (pad mod.product (by decide))
  have t := Values.carry j h
  rw [modulusMap] at t
  have b := A.map j
  have n := Values.num j nq
  have l := Values.num j nl
  obtain ⟨p,r⟩ := quotient b.facts nz nm n (Values.num j nd) l
    (pad mod.last (by decide)) (Values.succMap j sv) (Values.carry j dl) (pad pp (by decide))
  exact put n (within b n l r) (give t p)

/-- Dropping the additional quotient bound is sufficient in the other direction. -/
theorem restore (A : Base Γ) (h : Pf Γ (modulus a M u) 0)
    (pr : Pf Γ (prodF q u v) 48) (nq : Pf Γ (number q) 24) :
    Pf Γ (DecoderArithmetic.Path.divides a M v) (2^227+160) :=
  MP.Witness.Reach.Pure.finish A h nq (pad (A.facts.mulAt pr) (by decide))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
