import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedGraph

/-! # Initial graphs for addition

For an arbitrary natural x and empty z, the initial value b is x for
addition. Open the one-entry graph with input z
and output b. Use g, z, b as the three witnesses for iteration. The two
entry requirements coincide. The universal step is vacuous by emptiness
of z. The only set laws used for the construction are equality,
extensionality and pairing.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

open private LaverWA0.VonNeumannArithmetic.steps LaverWA0.VonNeumannArithmetic.iterate
  from Q5Bounds.Theory.VonNeumannArithmetic

def theory := [Order.eqRefl, Order.eqSymm, Order.eqTrans, Order.eqMem,
  GroundMatrix.Equality.extF, PureZFCore.sentence .pairing]

theorem env : Env theory := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · exact List.mem_cons_self
  · exact .tail _ List.mem_cons_self
  · exact .tail _ (.tail _ List.mem_cons_self)
  · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
  · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem supply : Supply start Fin.elim0 theory cap 14150 := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro p hp
  have a := GroundMatrix.Equality.startLaws.enlarge (show 16000 ≤ cap by decide) (Nat.le_refl 14150)
  simp only [theory, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a.refl
  · exact a.symm
  · exact a.trans
  · exact a.mem
  · exact a.ext
  · exact pairingAtSetup.enlarge (by decide) (by decide)

private abbrev inside := empty 0 :: number 1 ::
  (theory.map (rename Fin.succ)).map (rename Fin.succ)

private theorem ground : Env inside := (env.fresh.fresh.push (number 1)).push (empty 0)

private theorem close {p : HF.Formula 2} (t : Pf inside p 808) (r : depth p ≤ 512) :
    Pf theory (.all (.all (.imp (number 1) (.imp (empty 0) p)))) 820 := by
  apply t.impI.impI.allI.allI.enlarge _ le_rfl
  have m : depth (number (1 : Fin 2)) ≤ 20 := by decide +kernel
  have z : depth (empty (0 : Fin 2)) ≤ 2 := by decide +kernel
  simp only [price, depth, K, cap]
  omega

namespace add

private abbrev data : HF.Formula 3 := andF (entry 0 1 2) (functional 0)
private abbrev Δ := data :: inside.map (rename Fin.succ)

private theorem iteration :
    Pf Δ (LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 2 1 2) 200 := by
  have t : Pf Δ data 0 := get List.mem_cons_self
  have e := t.left (by decide +kernel)
  have f := t.right (by decide +kernel)
  have z : Pf Δ (empty 1) 0 := get (.tail _ List.mem_cons_self)
  have step : Pf Δ (LaverWA0.VonNeumannArithmetic.steps (successor 1 2) 0 2 1) 19 :=
    vacuous z (by decide +kernel)
  have a := f.andI step (by decide +kernel)
  have c := e.andI (e.andI a (by decide +kernel)) (by decide +kernel)
  have b := (ground.next data).refl 2
  have block := z.andI (b.andI c (by decide +kernel)) (by decide +kernel)
  have inner : Pf Δ (ex (andF (empty 2) (andF (.eq 3 0)
      (andF (entry 1 2 0) (andF (entry 1 2 3)
        (andF (functional 1) (LaverWA0.VonNeumannArithmetic.steps (successor 1 2) 1 3 2))))))) 156 :=
    Deriv.exI 2 block (by decide +kernel)
  have outer : Pf Δ (ex (ex (andF (empty 1) (andF (.eq 4 0)
      (andF (entry 2 1 0) (andF (entry 2 3 4)
        (andF (functional 2) (LaverWA0.VonNeumannArithmetic.steps (successor 1 2) 2 4 3)))))))) 168 :=
    Deriv.exI 1 inner (by decide +kernel)
  refine pad (d:=180) ?_ (by decide)
  unfold LaverWA0.VonNeumannArithmetic.iterate
  exact Deriv.exI 0 outer (by decide +kernel)

private theorem lifted :
    Deriv (andF (entry 0 (Fin.succ 0) (Fin.succ 1)) (functional 0) :: inside.map (rename Fin.succ))
      (rename Fin.succ (LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 1 0 1)) K 200 := by
  change Pf Δ (LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 2 1 2) 200
  exact iteration

private theorem body : Pf inside (plus 1 0 1) 808 := by
  have a := (ground.oneEntry 0 1).exE
    (q:=LaverWA0.VonNeumannArithmetic.iterate (.eq 0 1) (successor 1 2) 1 0 1)
    lifted (by decide +kernel) (by decide +kernel)
  have x : Pf inside (number 1) 0 := get (.tail _ List.mem_cons_self)
  have z := ground.zero (x:=0) (get List.mem_cons_self)
  have r := x.andI a (by decide +kernel)
  exact x.andI (z.andI r (by decide +kernel)) (by decide +kernel)

theorem initial : Pf theory seedF 820 :=
  close body (by decide +kernel)

end add

/-- The closed addition seed in the original setup context. -/
theorem seed : Fact start seedF cap :=
  (add.initial.transport le_rfl supply).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
