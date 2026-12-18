import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtomValue

/-! # The atomic laws on the exact two stack entries -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Row Row.Rejection Row.Rejection.Probe.Logic Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open Propositional (law)
open Term (tripleMap)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m op : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {i j k l a x y u v σ : Fin n} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)}

private theorem atPair (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (H : Atomic Γ op a i j)
    (ti : Pf Γ (tagged 0 i k) 64) (tj : Pf Γ (tagged 0 j l) 64)
    (left : Pf Γ (tripleF (s 4) i σ x) (2^234))
    (right : Pf Γ (tripleF (s 4) j σ y) (2^234)) :
    Move Γ (tuple op (s 4) σ i j u v) (rel op x y) (2^234+130) := by
  intro p q
  let P := tuple op (s 4) σ i j u v
  obtain ⟨i',b,_,sm⟩ := MP.parts (get (d:=0) (p:=P) (Γ:=P::Γ) List.mem_cons_self) p
  obtain ⟨j',t,_⟩ := MP.parts b sm
  have N := B.map (Force.addContext Γ P)
  have eu := singleValue N (extra P live) (extra P H.left) (extra P ti) (extra P left)
    (pad i' (by decide))
  have ev := singleValue N (extra P live) (extra P H.right) (extra P tj) (extra P right) j'
  exact Recognize.close p q (transportRelation (Gate.baseContext N.basis N.ground).env eu ev t)

/-- Both terms denote variables. Their given values therefore agree
with any values chosen by the atomic clause of the diagram. -/
theorem atom (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (hk : op = 2 ∨ op = 3) (H : Atomic Γ op a i j)
    (ti : Pf Γ (tagged 0 i k) 64) (tj : Pf Γ (tagged 0 j l) 64)
    (left : Pf Γ (tripleF (s 4) i σ x) (2^234))
    (right : Pf Γ (tripleF (s 4) j σ y) (2^234)) :
    Pf Γ (law (sat (s 2) (s 3) a σ) (rel op x y)) (2^235) := by
  have eq := atomicReading B.basis B.ground B (pad live (by decide)) hk H
  let P := sat (s 2) (s 3) a σ
  let Q := rel op x y
  have sq : depth Q ≤ 2000 := (relSize ..).le.trans (by decide)
  have sp : depth P ≤ 2000 := (satDepth ..).le.trans (by decide)
  have m := meaningSize op (s 4) σ i j
  have sm := fit (p:=law P (meaning op (s 4) σ i j)) (by simp only [law,depth_and,depth];omega)
  have fwd : Move Γ (meaning op (s 4) σ i j) (rel op x y) (2^234+130+54+54) := by
    refine Move.eliminate (Move.eliminate ?_)
    have fresh {m} (D : List (HF.Formula m)) :
        Force.extend Fin.succ D (D.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
    have e := Force.comp (fresh Γ) (fresh _)
    have L := carry e left
    have R := carry e right
    rw [tripleMap] at L R
    rw [relMap,relMap]
    have ii := MP.Tag.mapTag e ti
    have jj := MP.Tag.mapTag e tj
    exact atPair (u:=1) (v:=0) (B.map e) (carry e live) (H.map e)
      ii jj L R
  have new : Build (Q :: Γ) (meaning op (s 4) σ i j) Strong.K (2^234+72) := by
    apply Build.two x y
    rw [Line.rename_and,tripleMap,Line.rename_and,tripleMap,relMap]
    exact (done (extra Q left)).and ((done (extra Q right)).and (done
      (get (Γ:=Q::Γ) (p:=Q) (d:=0) List.mem_cons_self)))
  have lr := ap (extra P (fwd (m.trans (by decide)) sq)) (ap (extra P (eq.left sm))
    (get (d:=0) List.mem_cons_self))
  have rl := ap (extra Q (eq.right sm)) (new (fit (m.trans (by decide))))
  exact pad ((Recognize.close sp sq lr).andI (Recognize.close sq sp rl)
    (fit (by
      simp only [P,Q,depth_and,depth,satDepth,relSize]; decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
