import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice

/-! # Deriving the ultrafilter and fineness clauses from the bounded trace -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Superhuge (subset both notF ultrafilter fine)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)

variable {n : Nat} {Γ : List (HF.Formula n)} {M D J s l a b : Fin n}

theorem Has.proper (h : Has Γ M D J s l) :
    Pr Γ (.all (.imp (.mem 0 M.succ) (andF (subset 0 D.succ) (inhabited 0)))) 84 := by
  let Δ := HF.Formula.mem 0 M.succ :: Γ.map (rename Fin.succ)
  have q : Pr Δ (.mem 0 M.succ) 0 := take List.mem_cons_self
  have k := h.fresh.push (.mem 0 M.succ)
  have y := (k.read q).1.andI (k.nonempty q) (by measure_bound)
  exact y.impI.allI.enlarge (by measure_bound) le_rfl

theorem Has.upward (h : Has Γ M D J s l) :
    Pr Γ (.all (.all (.imp (.mem 1 M.succ.succ)
      (.imp (subset 1 0) (.imp (subset 0 D.succ.succ) (.mem 0 M.succ.succ)))))) 142 := by
  let Δ := subset 0 D.succ.succ :: subset 1 0 :: HF.Formula.mem 1 M.succ.succ ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have t := ((h.fresh.fresh.push (.mem 1 M.succ.succ)).push (subset 1 0)).push
    (subset 0 D.succ.succ)
  have a : Pr Δ (.mem 1 M.succ.succ) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have b : Pr Δ (subset 1 0) 0 := take (.tail _ List.mem_cons_self)
  have c : Pr Δ (subset 0 D.succ.succ) 0 := take List.mem_cons_self
  exact (t.increase a b c).impI.impI.impI.allI.allI.enlarge (by measure_bound) le_rfl

theorem Has.meet (h : Has Γ M D J s l) :
    Pr Γ (.all (.all (.imp (.mem 1 M.succ.succ)
      (.imp (.mem 0 M.succ.succ) (large .meet M.succ.succ 1 0))))) 316 := by
  let Δ := HF.Formula.mem 0 M.succ.succ :: HF.Formula.mem 1 M.succ.succ ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have t := (h.fresh.fresh.push (.mem 1 M.succ.succ)).push (.mem 0 M.succ.succ)
  have a : Pr Δ (.mem 1 M.succ.succ) 0 := take (.tail _ List.mem_cons_self)
  have b : Pr Δ (.mem 0 M.succ.succ) 0 := take List.mem_cons_self
  obtain ⟨xa,ha⟩ := t.read a
  obtain ⟨xb,hb⟩ := t.read b
  have v := t.largeSlice .meet 1 0 (pad xa (by decide)) (pad ha (by decide))
    (pad xb (by decide)) (pad hb (by decide))
  exact v.impI.impI.allI.allI.enlarge (by unfold large; measure_bound) le_rfl

theorem Has.alternative (h : Has Γ M D J s l) :
    Pr Γ (.all (.imp (subset 0 D.succ)
      (.imp (.imp (.mem 0 M.succ) .bot) (witness .complement M.succ 0)))) 360 := by
  let neg := HF.Formula.imp (.mem 0 M.succ) .bot
  let Δ := neg :: subset 0 D.succ :: Γ.map (rename Fin.succ)
  have t := (h.fresh.push (subset 0 D.succ)).push neg
  have x : Pr Δ (subset 0 D.succ) 0 := take (.tail _ List.mem_cons_self)
  have y : Pr Δ neg 0 := take List.mem_cons_self
  have no : Pr Δ (notF (hit J.succ s.succ 0)) 54 := by
    let v := hit J.succ s.succ 0
    have w : Pr (v :: Δ) v 0 := take List.mem_cons_self
    have a := (t.push v).write (x.weaken (fun _ i => .tail _ i)) w
    have c := ap (y.weaken (fun _ i => .tail _ i)) a
    exact c.impI.enlarge (by unfold v; measure_bound) le_rfl
  have v := t.largeSlice .complement D.succ 0 (pad (selfSub _ _) (by decide))
    (pad t.seed (by decide)) (pad x (by decide)) (pad no (by decide))
  exact (forget v).impI.impI.allI.enlarge (by unfold witness neg; measure_bound) le_rfl

theorem Has.cones (h : Has Γ M D J s l) : Pr Γ (fine M l) 358 := by
  let Δ := HF.Formula.mem 0 l.succ :: Γ.map (rename Fin.succ)
  have t := h.fresh.push (.mem 0 l.succ)
  have x : Pr Δ (.mem 0 l.succ) 0 := take List.mem_cons_self
  have v := t.largeSlice .cone D.succ 0 (pad (selfSub _ _) (by decide))
    (pad t.seed (by decide)) (pad x (by decide)) (pad (t.inRange x) (by decide))
  exact (forget v).impI.allI.enlarge (by unfold witness; measure_bound) le_rfl

theorem Has.filter (h : Has Γ M D J s l) : Pr Γ (ultrafilter M D) 456 := by
  have a := h.meet.andI h.alternative (by unfold large witness; measure_bound)
  have b := h.upward.andI a (by unfold large witness; measure_bound)
  have c := h.proper.andI b (by unfold large witness; measure_bound)
  exact h.full.andI c (by unfold large witness; measure_bound)

abbrev premises := laws (0 : Fin 5) 1 2 3 4
def result : HF.Formula 5 := andF (ultrafilter 0 1) (fine 0 4)

theorem ordinary : Pr premises result 480 := by
  have t : Has premises 0 1 2 3 4 := ⟨fun _ e => e⟩
  exact t.filter.andI t.cones (by decide +kernel)

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
