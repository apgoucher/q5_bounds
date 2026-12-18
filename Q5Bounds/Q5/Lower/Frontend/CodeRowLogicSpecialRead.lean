import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialStage

/-! # Uniform testing of a finite table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {H N c : Fin n}
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
  fun _ h => List.mem_map_of_mem h

theorem Stage.intro (l M H r v : Fin n)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i s z D, Mod Δ (g M) i s z D → Pf Δ (.mem i (g l)) 0 →
        Pf Δ (Bit D (g H) i (g r) (g v)) d) :
    Pf Γ (Stage l M H r v) (d+32) := by
  let N := number (0 : Fin (n+1))
  let L := HF.Formula.mem 0 l.succ
  let Θ := L :: N :: Γ.map (rename Fin.succ)
  let a := Force.comp (Values.bind Γ N) (Force.addContext _ L)
  let j := Force.comp (fresh Θ) (Force.comp (fresh _) (fresh _))
  let S := successor (3 : Fin (n+4)) 2
  let T := prodF M.succ.succ.succ.succ 2 1
  let Z := successor (1 : Fin (n+4)) 0
  let k := Force.comp j (Force.comp (Force.addContext _ S)
    (Force.comp (Force.addContext _ T) (Force.addContext _ Z)))
  have h : Pf Θ N 0 := get (.tail _ List.mem_cons_self)
  have t : Pf Θ L 0 := get List.mem_cons_self
  have b := body (Force.comp a k) 3 2 1 0
    ⟨pad (Values.num k h) (by decide),get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩ (carry k t)
  apply b.impI.impI.impI.allI.allI.allI.impI.impI.allI.enlarge _ (by omega)
  have := Bit.size (0 : Fin (n+4)) H.succ.succ.succ.succ 3 r.succ.succ.succ.succ v.succ.succ.succ.succ
  simp only [price,depth,S,T,Z,N,L,Unpair.prodDepth,AddAdvance.succDepth,
    AddAdvance.numDepth,AddSeed.K,GroundMatrix.Terms.Addition.cap,Function.comp_apply,id_eq]
  omega

theorem Stage.hit (stage : Pf Γ (Stage l M H r v) 0)
    (m : Mod Γ M i s z D) (il : Pf Γ (.mem i l) 0) :
    Pf Γ (Bit D H i r v) 1000 := by
  have y := (stage.allE i).enlarge (max_le le_rfl (fit ((Stage.size ..).trans (by decide)))) le_rfl
  simp only [rename,Line.rename_number,Entry.map] at y
  let A := HF.Formula.all (.all (.all (Entry M.succ.succ.succ H.succ.succ.succ
    r.succ.succ.succ v.succ.succ.succ i.succ.succ.succ 2 1 0)))
  have u : Pf Γ A 514 := ap (ap y m.ni) il
  have a : price A ≤ AddSeed.K := fit (by
    have := Entry.size M.succ.succ.succ H.succ.succ.succ r.succ.succ.succ v.succ.succ.succ
      i.succ.succ.succ 2 1 0
    simp only [A,depth]; omega)
  have t := (u.allE s).enlarge (max_le le_rfl a) le_rfl
  simp only [rename,Entry.map] at t
  let B := HF.Formula.all (.all (Entry M.succ.succ H.succ.succ r.succ.succ v.succ.succ
    i.succ.succ s.succ.succ 1 0))
  have b : price B ≤ AddSeed.K := fit (by
    have := Entry.size M.succ.succ H.succ.succ r.succ.succ v.succ.succ i.succ.succ s.succ.succ 1 0
    simp only [B,depth]; omega)
  have g := ((show Pf Γ B 516 from t).allE z).enlarge (max_le le_rfl b) le_rfl
  simp only [rename,Entry.map] at g
  let C := HF.Formula.all (Entry M.succ H.succ r.succ v.succ i.succ s.succ z.succ 0)
  have c : price C ≤ AddSeed.K := fit (by
    have := Entry.size M.succ H.succ r.succ v.succ i.succ s.succ z.succ 0
    simp only [C,depth]; omega)
  have h := ((show Pf Γ C 518 from g).allE D).enlarge (max_le le_rfl c) le_rfl
  rw [Entry.map] at h
  exact pad (ap (ap (ap h m.first) m.product) m.last) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
