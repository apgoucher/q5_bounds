import Q5Bounds.Q5.Lower.Frontend.CodePatchEntries

/-! # Classifying entries in the new graph

At the chosen key, a surviving pair must equal the new code. At any
other key the same code already proves an entry in the old graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Patch
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}
open AddSeed
variable {a b c g h i j t p q r s A C S : Fin n}
open AddAdvance (neg patch patchF patched retain)

open SetArithmetic (two)
open private AddSeed.compare from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare

private theorem State.atKey (k : State Γ g v w p A h) (e : Pf Γ (.eq v i) 0)
    (u : Pf Γ (row i a q h) 0) : Pf Γ (.eq q p) 256 := by
  obtain ⟨d,m⟩ := rowParts u
  have yes := keyOf k.env d (pad e (by decide))
  have r : Pf (neg (.eq q p) :: Γ) (neg (.eq q p)) 0 := get List.mem_cons_self
  have no := (ap (extra _ (k.read m)) r).right (of_decide_eq_true rfl)
  have bad := ap no (extra _ yes)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem moveKey (e : Env Γ) (d : Pf Γ (.eq q p) 0) (v : Fin n) :
    Pf Γ (.imp (key v p) (key v q)) 93 := by
  have a : AddAdvance.Agree Γ (two p v) (two q v) 5 := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))
    · exact ⟨e.symm d, pad d (by decide)⟩
    · exact ⟨pad (e.refl v) (by decide), pad (e.refl v) (by decide)⟩
  exact AddAdvance.congrFull e (key (1 : Fin 2) 0) (by decide) _ _ a (by decide)

private theorem State.offKey (k : State Γ g v w p A h) (e : Pf Γ (neg (.eq v i)) 0)
    (u : Pf Γ (row i a q h) 0) : Pf Γ (entry g i a) 285 := by
  obtain ⟨d,m⟩ := rowParts u
  have no := notKeyOf k.env d (pad e (by decide))
  have yes := keyOf k.env k.code (pad (k.env.refl v) (by decide))
  have t : Pf (.eq q p :: Γ) (.eq q p) 0 := get List.mem_cons_self
  have z := ap (moveKey (k.env.push _) t v) (extra _ yes)
  have b : Pf Γ (neg (.eq q p)) 224 :=
    (ap (extra _ no) z).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have old := (ap (k.read m) b).left (of_decide_eq_true rfl)
  exact writeEntry d old (by decide)

private theorem State.sameCode (k : State Γ g v w p A h) (e : Pf Γ (.eq v i) 0)
    (l : Pf Γ (row i a q h) 0) (r' : Pf Γ (row i b r h) 0) :
    Pf Γ (.eq a b) 435 := by
  have t := k.env.trans (k.atKey e l) (k.env.symm (k.atKey e r'))
  let d := HF.Formula.eq q r
  have c := AddSeed.compare (k.env.push d)
    (extra d (rowParts l).1) (extra d (rowParts r').1) (get List.mem_cons_self)
  exact (t.cut c).enlarge (of_decide_eq_true rfl) le_rfl

private theorem oldFunction (u : Pf Γ (functional g) 0) (i a b : Fin n) :
    Pf Γ (.imp (entry g i a) (.imp (entry g i b) (.eq a b))) 6 := by
  apply (((u.allE i).allE a).allE b).enlarge _ le_rfl
  simp only [price,depth_rename,depth,entryDepth,K,cap]
  exact of_decide_eq_true rfl

private theorem State.bothOld (k : State Γ g v w p A h) (e : Pf Γ (neg (.eq v i)) 0)
    (l : Pf Γ (row i a q h) 0) (r' : Pf Γ (row i b r h) 0) :
    Pf Γ (.eq a b) 287 :=
  ap (ap (oldFunction k.func i a b) (k.offKey e l)) (k.offKey e r')

theorem State.compareRows (k : State Γ g v w p A h)
    (l : Pf Γ (row i a q h) 0) (r' : Pf Γ (row i b r h) 0) :
    Pf Γ (.eq a b) 459 := by
  let t := HF.Formula.eq v i
  have e : Pf (neg t :: Γ) (neg t) 0 := get List.mem_cons_self
  have split : Pf Γ (orF t (neg t)) 2 := e.impI.enlarge (of_decide_eq_true rfl) le_rfl
  have s := (k.push t).sameCode (get List.mem_cons_self) (extra t l) (extra t r')
  have u := (k.push (neg t)).bothOld e (extra _ l) (extra _ r')
  exact AddAdvance.choose split s u
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Patch
end
