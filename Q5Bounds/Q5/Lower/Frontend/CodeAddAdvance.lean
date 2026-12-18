import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceRun

/-! # Addition at a successor from an update law and membership asymmetry

Both input sentences concern arbitrary sets. The arithmetic deduction
costs 1250 above the height of the supplied set laws and has the same
rank bound as the addition seed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

def graph (x y c : Fin n) :=
  andF (number x) (andF (number y) (andF (number c) (run x y c)))

theorem graphDepth (x y c : Fin n) : depth (graph x y c) = 77 := by
  simp only [graph,depth_and,numDepth,runDepth]
  rfl

private theorem introGraph (nx : Pf Γ (number x) 24) (ny : Pf Γ (number y) 600)
    (nc : Pf Γ (number c) 600) (u : Pf Γ (run x y c) 1152) : Pf Γ (graph x y c) 1224 := by
  have v := nc.andI u (by rw [price,depth_and,numDepth,runDepth]; decide)
  have w := ny.andI v (by simp only [price,depth_and,numDepth,runDepth]; decide)
  exact nx.andI w (by change price (graph x y c) ≤ K; rw [price,graphDepth]; decide)

theorem Basis.sum (k : Basis Γ) (a : Pf Γ (graph x y c) 0)
    (s : Pf Γ (successor y v) 24) (t : Pf Γ (successor c w) 24) :
    Pf Γ (graph x v w) 1224 := by
  have f : price (graph x y c) ≤ K := by rw [price,graphDepth]; decide
  have p : price (andF (number y) (andF (number c) (run x y c))) ≤ K := by
    simp only [price,depth_and,numDepth,runDepth]
    decide
  have r : price (andF (number c) (run x y c)) ≤ K := by
    rw [price,depth_and,numDepth,runDepth]
    decide
  have b := a.right f
  have d := b.right p
  exact introGraph (a.left f)
    (isSuccNumber k.env (pad (b.left p) (by decide)) s)
    (isSuccNumber k.env (pad (d.left r) (by decide)) t)
    (k.advance (pad s (by decide)) (pad t (by decide)) (d.right r))

def premises := noCycle :: patchF :: AddSeed.theory

private theorem basis : Basis premises :=
  ⟨(AddSeed.env.push patchF).push noCycle,List.mem_cons_self,.tail _ List.mem_cons_self⟩

private def five := ((((premises.map (rename Fin.succ)).map (rename Fin.succ)).map
  (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)

private theorem close {a b c d : HF.Formula 5} (u : Pf (c :: b :: a :: five) d 1224)
    (ha : depth a ≤ 77) (hb : depth b ≤ 77) (hc : depth c ≤ 77) (hd : depth d ≤ 77) :
    Pf premises (.all (.all (.all (.all (.all (a.imp (b.imp (c.imp d)))))))) 1250 := by
  unfold five at u
  apply u.impI.impI.impI.allI.allI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K,cap]
  omega

theorem pureAdvance : Pf premises advanceF 1250 := by
  let a := graph (4 : Fin 5) 3 2
  let b := successor (3 : Fin 5) 1
  let c := successor (2 : Fin 5) 0
  have k : Basis (c :: b :: a :: five) :=
    ((basis.fresh.fresh.fresh.fresh.fresh.push a).push b).push c
  have u := k.sum (x:=4) (y:=3) (c:=2) (v:=1) (w:=0)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact close (a:=a) (b:=b) (c:=c) (d:=graph 4 1 0) u (graphDepth ..).le (by decide +kernel)
    (by decide +kernel) (graphDepth ..).le

theorem priced (a : Fact start noCycle d) (b : Fact start patchF e) :
    Fact start advanceF (max 14150 (max d e) + 1250) := by
  have s : Supply start Fin.elim0 premises cap (max 14150 (max d e)) := by
    refine ⟨fun i => i.elim0, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact a.enlarge le_rfl (by omega)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact b.enlarge le_rfl (by omega)
    exact (AddSeed.supply.facts p hp).enlarge le_rfl (by omega)
  exact pureAdvance.transport le_rfl s

theorem advance (a : Fact start noCycle (cap - 1250)) (b : Fact start patchF (cap - 1250)) :
    Fact start advanceF cap := (priced a b).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
