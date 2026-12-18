import Q5Bounds.Q5.Lower.Frontend.CodeSearchJoint

/-! # Combining adjunction and a single Separation instance

Specialise Separation with the actual set returned by adjunction.
The key is still universally quantified after that witness is chosen. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open AddSeed

def parts : List (HF.Formula 0) := [adjoinF,RawSeparate.sepF Patch.P]

theorem assemble : Pf parts sentence 128 := by
  let Δ := (parts.map (rename Fin.succ)).map (rename Fin.succ)
  have j : Order.closed 2 adjoinF ∈ Δ :=
    List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self)
  have a : Pf Δ (ex (insertAt 2 1 0)) 4 :=
    Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0) (p:=ex (insertAt 2 1 0))
      (get (d:=0) j) (two 0 1) (fun i => i.elim0) (by decide +kernel)
  let Γ := insertAt (2 : Fin 3) 1 0 :: Δ.map (rename Fin.succ)
  have b : Pf Γ (insertAt 2 1 0) 0 := get List.mem_cons_self
  have c : Order.closed 4 (RawSeparate.sepF Patch.P) ∈ Γ.map (rename Fin.succ) :=
    List.mem_map_of_mem (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem
      (List.mem_map_of_mem (.tail _ List.mem_cons_self)))))
  have s : Pf (Γ.map (rename Fin.succ)) (Patch.separate 2 3 0 1) 10 :=
    Deriv.specialiseBlock (n:=0) (m:=5) (ρ:=Fin.elim0) (p:=Patch.separate 1 2 3 0)
      (get (d:=0) c) (fun i : Fin 5 => (⟨(i.val+1)%4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
      (fun i => i.elim0) (by decide +kernel)
  have t : Pf Γ (strong 2 1 0) 40 :=
    (b.andI s.allI (by decide +kernel)).enlarge (by decide +kernel) (by decide)
  have f := Deriv.exFresh (p:=strong 2 1 0) t (by decide +kernel)
  have e := Deriv.exE (q:=choose 1 0) a f (by decide +kernel) (by decide +kernel)
  exact e.allI.allI.enlarge (by decide +kernel) (by decide)

variable {Ω : List (HF.Formula 1)}

theorem combine (a : AtEach (site (prepared Ω)) Force.progressSite adjoinF (24*Force.T))
    (s : AtEach (site (prepared Ω)) Force.progressSite (RawSeparate.sepF Patch.P) (60*Force.T)) :
    Supply Ω := by
  intro m Δ f i p v
  have c := (setupNumbers (checks (prepared Ω))).map i
  apply Force.pad (d:=60*Force.T+20*128) _ (by decide)
  have small : ∀ u ∈ parts, depth u ≤ 2^238 := by
    intro u k
    simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl | rfl <;> decide +kernel
  apply Force.forceFromBound (cap:=2^238) (base:=3*Force.T) (by decide) (by decide)
    (Force.persistBound (by decide) (by decide)) (Force.dneBound (by decide) (by decide))
    assemble (by decide) small c.data.order v (fun i => i.elim0) _ (by decide)
  intro u k
  simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl | rfl
  · exact Force.pad (a i v) (by decide)
  · exact s i v

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
