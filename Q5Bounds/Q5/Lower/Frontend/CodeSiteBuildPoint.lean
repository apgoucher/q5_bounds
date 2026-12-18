import Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductTable
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap

/-! # The retained table at one live assignment

Read a separated triple, or recover the guard on its value from the
history witness before storing it. The temporary lookup table then
identifies that history predicate with the original term equation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open DecoderLookup (termTest iffF readF stepF histF readDepth stepDepth histDepth numberDepth iffDepth)
open GuardRewrite.Lookup (table original tripleDepth originalDepth)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U L T i s x : Fin n} {p : HF.Formula n}

def slots (U L : Fin n) : Fin 4 → Fin n :=
  Fin.cases U (fun _ => L)

theorem slotsMap (f : Fin n → Fin m) :
    f ∘ slots U L = slots (f U) (f L) :=
  funext (Fin.cases rfl fun _ => rfl)

theorem termMap (e : Force.extend f Γ Δ)
    (a : Pf Γ (Strong.law termTest U T (slots U L)) 0) :
    Pf Δ (Strong.law termTest (f U) (f T) (slots (f U) (f L))) 0 := by
  have r := carry e a
  rw [Strong.renameLaw,slotsMap] at r
  exact r

private theorem liveValue (m : Pf Γ (readF L U s i x) 0) :
    Pf Γ (.mem x U) 128 := by
  let B := andF (histF L.succ U.succ s.succ 0 i.succ)
    (stepF L.succ U.succ s.succ 0 i.succ x.succ)
  have a : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have b := a.right (fit (by simp only [depth_and,histDepth,stepDepth]; decide))
  have c := b.left (fit ((stepDepth L.succ U.succ s.succ 0 i.succ x.succ).le.trans (by decide)))
  exact pad (m.exE (p:=B) (q:=.mem x U) c
    (room (by simp only [depth_ex,B,depth_and,histDepth,stepDepth]; decide))
    (room (by rw [depth]; decide))) (by decide)

private theorem writeTerm (G : Ground Γ U)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128)
    (h : Pf Γ (readF L U s i x) 0) : Pf Γ (tripleF T i s x) 30000 := by
  rw [termSelector] at law
  refine pad (writeTriple G termPayloadSize law ni hs (liveValue h) ?_) (by decide)
  rw [termActual]
  exact h

theorem point (G : Ground Γ U) (lt : Pf Γ (table L U) 512)
    (law : Pf Γ (Strong.law termTest U T (slots U L)) 0)
    (ni : Pf Γ (number i) 512) (hs : Pf Γ (.mem s U) 128) (x : Fin n) :
    Pf Γ (iffF (tripleF T i s x) (original.satF U s i x)) 30357 := by
  let A := tripleF T i s x
  let B := readF L U s i x
  have e := Force.addContext Γ A
  have g := Force.addContext Γ B
  have l : Pf (A :: Γ) B 30000 :=
    readTerm (i:=i) (s:=s) (x:=x) (G.map e) (termMap e law) (get List.mem_cons_self)
  have r : Pf (B :: Γ) A 30000 :=
    writeTerm (G.map g) (termMap g law) (extra B ni) (extra B hs) (get List.mem_cons_self)
  have fwd : Pf Γ (A.imp B) 30002 := l.impI.enlarge
    (max_le le_rfl (fit (by simp only [A,B,depth,tripleDepth,readDepth]; decide))) le_rfl
  have rev : Pf Γ (B.imp A) 30002 := r.impI.enlarge
    (max_le le_rfl (fit (by simp only [A,B,depth,tripleDepth,readDepth]; decide))) le_rfl
  have v : Pf Γ (iffF A B) 30026 := fwd.andI rev
    (fit (by simp only [A,B,depth_and,depth,tripleDepth,readDepth]; decide))
  exact GuardRewrite.Lookup.row (pad lt (by decide)) (pad hs (by decide))
    (pad ni (by decide)) (pad (G.belowNumber (pad ni (by decide))) (by decide)) v (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Construct
end
