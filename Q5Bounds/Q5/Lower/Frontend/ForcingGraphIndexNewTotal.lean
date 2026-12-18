import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewCollect
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewTags

/-! # Totality of ranks and levels in the setup context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open Line.Ground (inductionF progressiveF beforeF depth_induction)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Source.Forcing.Realize.Critical (context)
open FirstHead (powerLaw)

theorem progressAt (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (pw : closed n powerLaw ∈ Γ)
    (cl : closed n (Hierarchy.collectF (collectP k)) ∈ Γ)
    (fil : closed n (PathSeparate.sepF (goodP k)) ∈ Γ)
    (tag : closed n (PathSeparate.sepF (tagP k)) ∈ Γ)
    (a : Pf Γ (ready k x) 0) : Pf Γ (available k x) 5303 := by
  have t := ap (collectAt cl x) (foundOf a)
  refine openOne (e:=5255) t (by rw [depth_ex]; have := collectedDepth k x.succ 0; omega)
    ((availableDepth ..).trans (by decide)) ?_
  intro Δ₁ i c
  rw [availableMap]
  have filt := filterAt (DecoderArithmetic.Values.closedMap i fil) 0
  refine openOne (e:=5207) filt (by rw [depth_ex]; have := filterDepth k (0 : Fin (n+1)).succ 0; omega)
    ((availableDepth ..).trans (by decide)) ?_
  intro Δ₂ j h
  rw [availableMap]
  refine openOne (e:=5159) ((un.map (comp i j)).give 0)
    (of_decide_eq_true rfl) ((availableDepth ..).trans (by decide)) ?_
  intro Δ₃ l r
  rw [availableMap]
  have e := comp (comp i j) l
  have u := carry l h
  have v := carry (comp j l) c
  rw [renFilter] at u
  rw [renCollected] at v
  have b := E.map e
  have d := un.map e
  have m := makeTags b (e _ pair) d (DecoderArithmetic.Values.closedMap e pw)
    (DecoderArithmetic.Values.closedMap e tag) 0 x.succ.succ.succ
  exact fromTags (U:=0) b (e _ pair) d u r v m

def predicate (k : Operation) : HF.Formula 1 := available k 0
def total (k : Operation) : HF.Formula 0 := .all (predicate k)
def laws (k : Operation) : List (HF.Formula 0) :=
  inductionF (predicate k) :: Hierarchy.collectF (collectP k) :: PathSeparate.sepF (goodP k) ::
  PathSeparate.sepF (tagP k) :: powerLaw :: PureZFCore.sentence .union ::
  PureZFCore.sentence .pairing :: RawSeparate.laws

theorem predicateDepth (k : Operation) : depth (predicate k) ≤ 52 := availableDepth k _

theorem construct (k : Operation) : Pf (laws k) (total k) 5310 := by
  let Δ := beforeF (predicate k) :: (laws k).map (rename Fin.succ)
  have u (p) (i : p ∈ (laws k)) : closed 1 p ∈ Δ := by
    have e : (Fin.succ : Fin 0 → Fin 1) = Fin.elim0 := funext fun i => i.elim0
    rw [closed,← e]
    exact .tail _ (List.mem_map_of_mem i)
  have w (p) (i : p ∈ RawSeparate.laws) := u p
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))))
  have E : Order.EqEnv Δ :=
    ⟨w _ (.head _),w _ (.tail _ (.head _)),w _ (.tail _ (.tail _ (.head _))),
      w _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
  have h : Pf Δ (beforeF (predicate k)) 0 := get List.mem_cons_self
  rw [beforeF,predicate,availableMap] at h
  have f : Pf Δ (predicate k) 5303 :=
    progressAt (k:=k) (x:=0) E (u _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
      (u _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (u _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      (u _ (.tail _ (.head _))) (u _ (.tail _ (.tail _ (.head _))))
      (u _ (.tail _ (.tail _ (.tail _ (.head _))))) h
  have p : Pf (laws k) (progressiveF (predicate k)) 5309 :=
    (done f).imp.all (by
      have := (predicateDepth k)
      simp only [beforeF,depth,depth_rename]
      omega)
  have ind : Pf (laws k) (inductionF (predicate k)) 0 := get List.mem_cons_self
  exact ap ind p

theorem supply (k : Operation) : Supply context Fin.elim0 (laws k) K (2^253+4636) := by
  refine ⟨fun i => i.elim0,?_⟩
  intro p hp
  rw [Line.read_ambient]
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (Hierarchy.inductionGround (predicate k) ((predicateDepth k).trans (by decide))).enlarge
      (by decide) le_rfl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (Hierarchy.give (p:=collectP k) ((childDepth k (0 : Fin 2) 1).trans (by decide))).1.enlarge
      le_rfl (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (PathSeparate.sepGround (goodP k) (by decide) ((goodDepth ..).trans (by decide))).enlarge
      (by decide) (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (PathSeparate.sepGround (tagP k) (by decide) ((reasonDepth ..).trans (by decide))).enlarge
      (by decide) (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Hierarchy.Power.ground.enlarge (by decide) (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact RawUnion.ground.enlarge (by decide) (by decide)
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Pairing.ground.enlarge (by decide) (by decide)
  exact (RawSeparate.startLaws p hp).enlarge (by decide) (by decide)

theorem atSetup (k : Operation) :
    Source.Deduction context (GraphKit.ambient (total k) Fin.elim0) K (2^253+9946) := by
  have u := (construct k).transport le_rfl (supply k)
  rw [Line.read_ambient] at u
  exact u

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
