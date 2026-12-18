import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSep
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

/-! # Reading the predicate of a filtered set at an arbitrary later stack -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit room pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Row.Propositional (law lawSize)
open Source.Forcing.Decoder (four four_map)
open DecoderLookup (orderedDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {Q : HF.Formula n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {U D X B x y p b z t u v : Fin n}

open HistoryAgreement.Graph (Ground)
open Unary.Alignment (takeBoth)
open Row.Rejection.Trail (Fits done)

/-- A comparison at every stack actually chosen by the existential. -/
def SepShift (Γ : List (HF.Formula n)) (U D p y B v : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ u, Pf Δ (ordered (f y) (f B) u) 0 →
      Pf Δ (law (sat (f U) (f D) (f p) u) (sat (f U) (f D) (f p) (f v))) (2^236)

theorem SepShift.map (h : SepShift Γ U D p y B v) (e : Force.extend f Γ Δ) :
    SepShift Δ (f U) (f D) (f p) (f y) (f B) (f v) :=
  fun j => h (Force.comp e j)

private theorem satRoom (U D p u v : Fin n) :
    price (law (sat U D p u) (sat U D p v)) ≤ Strong.K :=
  fit ((lawSize (by rw [satDepth]; decide) (by rw [satDepth]; decide)).trans (by decide))

theorem SepShift.send (h : SepShift Γ U D p y B v) (w : Pf Γ (sepPoint y U D p B) 51) :
    Pf Γ (sat U D p v) (2^236+1000) := by
  refine pad (takeBoth (d:=2^236+100) w ((sepPointSize ..).trans (by decide))
    (by rw [satDepth]; decide) ?_) (by decide)
  intro Δ e s o
  rw [satMap]
  exact pad (ap ((h e 0 o).left (satRoom ..)) s) (by decide)

theorem SepShift.pull (h : SepShift Γ U D p y B v) (a : Ground Γ U)
    (ly : Pf Γ (.mem y U) 0) (lB : Pf Γ (.mem B U) 0) (s : Pf Γ (sat U D p v) 24) :
    Pf Γ (sepPoint y U D p B) (2^236+10000) := by
  refine pad (withLivePair (d:=2^236+256) a ly lB ((sepPointSize ..).trans (by decide)) ?_)
    (by decide)
  intro m Δ f e u _ o
  have t := carry e s
  rw [satMap] at t
  have l := ap ((h e u o).right (satRoom ..)) t
  rw [sepPointMap]
  have k : Fits Δ (sepPoint (f y) (f U) (f D) (f p) (f B)) (2^236+256) := by
    unfold sepPoint
    refine (Fits.some (d:=2^236+80) u ?_).pad (by decide)
    rw [Line.rename_and,satMap,Order.renameOrdered]
    exact ((done l).and (done o)).pad (by decide)
  exact k ((sepPointSize ..).trans (by decide))

private theorem partSize (y x U D p v : Fin n) :
    depth (andF (.mem y x) (sat U D p v)) ≤ 220 := by
  rw [depth_and,depth,satDepth]; decide

theorem SepShift.result (h : SepShift Γ U D p y B v) (a : Ground Γ U)
    (ly : Pf Γ (.mem y U) 0) (lB : Pf Γ (.mem B U) 0)
    (w : Pf Γ (Strong.law sepFilter x b (four U D p B)) 0) :
    Pf Γ (law (.mem y b) (andF (.mem y x) (sat U D p v))) (2^236+2^228) := by
  let P := HF.Formula.mem y b
  let Q := andF (.mem y x) (sat U D p v)
  have r := sepRow w y
  have s := fit ((sepRowSize y b x U D p B).trans (by decide))
  have t := fit ((sepPartSize y x U D p B).trans (by decide))
  have l := ap (extra P (r.left s)) (get (d:=0) List.mem_cons_self)
  have l' := SepShift.send (h.map (Force.addContext Γ P)) (l.right t)
  have a₁ : Fits Γ (P.imp Q) (2^236+1100) :=
    (((done (l.left t)).and (done l')).imp).pad (by decide)
  have e := Force.addContext Γ Q
  have q : Pf (Q::Γ) Q 0 := get List.mem_cons_self
  have z := fit ((partSize y x U D p v).trans (by decide))
  have t' := SepShift.pull (h.map e) (a.map e) (extra Q ly) (extra Q lB) (q.right z)
  have i := ap (extra Q (r.right s)) ((q.left z).andI t' t)
  have a₂ : Fits Γ (Q.imp P) (2^236+11000) := (done i).imp.pad (by decide)
  have sq : depth (law P Q) ≤ 814 := lawSize (of_decide_eq_true rfl)
    ((partSize ..).trans (by decide))
  exact ((a₁.and a₂).pad (by decide)) (sq.trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
