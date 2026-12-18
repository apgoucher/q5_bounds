import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureComparePure

/-! # Ordinals in a transitive set fixed by the graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open CodeInduction
open Line.Ground (inductionF)
open Superhuge (subset both uncountableCardinal)
open Q5Bounds.Frontend.SetProof.Order (closed EqEnv)
open SetArithmetic (rename two)

def tests : List (HF.Formula 7) :=
  [closed 7 Order.eqRefl,closed 7 Order.eqSymm,closed 7 Order.eqTrans,closed 7 Order.eqMem,
   closed 7 GroundMatrix.Equality.extF,closed 7 reverseLaw,rename (two 0 1) (inductionF outer),
   transitiveFormula 0,uncountableCardinal 1,.mem 1 2,low 0 1,.imp (.mem 1 0) (.eq 1 2)]

private theorem env : Logic tests :=
  ⟨⟨List.get_mem tests (0 : Fin 12),List.get_mem tests (1 : Fin 12),List.get_mem tests (2 : Fin 12),List.get_mem tests (3 : Fin 12)⟩,
    take (List.get_mem tests (4 : Fin 12)),take (List.get_mem tests (5 : Fin 12))⟩

theorem allCases : Pr tests (.all (contrast 0)) 277 :=
  universal (x:=0) (y:=1) env (take (List.get_mem tests (6 : Fin 12)))

private theorem outside : Pr tests (.imp (.mem 1 0) .bot) 310 := by
  have i := Force.addContext tests (.mem 1 0)
  have h : Pr tests (contrast 2) 279 := specialize allCases 2 (by decide)
  have m : Pr tests (.mem 1 2) 0 := take (List.get_mem tests (9 : Fin 12))
  have r : Pr tests (.imp (.mem 1 0) (.eq 1 2)) 0 := take (List.get_mem tests (11 : Fin 12))
  have e : Pr _ (.eq 1 2) 1 := ap (move i r) (take (d:=0) List.mem_cons_self)
  have own := transfer (env.map i) (z:=2) e (move i m)
  exact (ap (move i (h.left (by decide))) own).impI.enlarge (by decide) (by decide)

private theorem upper :
    Pr (ordinalFormula 0 :: tests.map (rename Fin.succ)) (.imp (.mem 0 1) (.mem 0 2)) 420 := by
  let Δ := (HF.Formula.mem (0 : Fin 8) 2).imp .bot :: HF.Formula.mem 0 1 ::
    ordinalFormula 0 :: tests.map (rename Fin.succ)
  have i : Force.extend Fin.succ tests Δ :=
    fun _ j => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem j)))
  have o : Pr Δ (ordinalFormula 0) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have m : Pr Δ (.mem 0 1) 0 := take (.tail _ List.mem_cons_self)
  have a : Pr Δ (.imp (.mem 0 2) .bot) 0 := take List.mem_cons_self
  have k : Pr tests (uncountableCardinal 1) 0 := take (List.get_mem tests (8 : Fin 12))
  have ok : Pr Δ (ordinalFormula 2) 24 := move i (k.left (by decide))
  have out : Pr Δ (.imp (.mem 2 1) .bot) 310 := move i outside
  have down : Pr tests (transitiveFormula 0) 0 := take (List.get_mem tests (7 : Fin 12))
  have edge : Pr Δ (.imp (.mem 2 0) (.mem 2 1)) 5 :=
    specialize (ap (specialize (move i down) 0 (by decide)) m) 2 (by decide)
  have b : Pr Δ (.imp (.mem 2 0) .bot) 313 := by
    have j := Force.addContext Δ (.mem 2 0)
    exact (ap (move j out) (ap (move j edge) (take (d:=0) List.mem_cons_self))).impI.enlarge
      (by decide) le_rfl
  have c : Pr Δ (contrast 0) 279 := specialize (move i allCases) 0 (by decide)
  have t := ap (c.right (by decide)) o
  have eq : Pr Δ (.eq 0 2) 314 := ap (ap (ap (specialize t 2 (by decide)) ok) a) b
  exact (ap out (transfer (env.map i) eq m)).impI.classical.impI.enlarge (by decide) (by decide)

theorem trace : Pr tests (ordinals 0 1) 512 := by
  have i := Order.added (ordinalFormula (0 : Fin 8)) tests
  have l : Pr tests (low 0 1) 0 := take (List.get_mem tests (10 : Fin 12))
  have t : Pr (ordinalFormula 0 :: tests.map (rename Fin.succ))
      (.imp (.mem 0 2) (.mem 0 1)) 2 := specialize (move i l) 0 (by decide)
  exact (upper.andI t (by decide)).impI.allI.enlarge (by decide) (by decide)

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick.Comparison
end
