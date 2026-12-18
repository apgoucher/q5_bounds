import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryIntro
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagUnit
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialLive
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct

/-! # Constructing the code of a free variable in the current row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {i T N a z x U L h τ : Fin n}

theorem takeBoth {p q : HF.Formula (n+1)}
    (t : Pf Γ (ex (andF p q)) e) (s : depth (ex (andF p q)) ≤ 4000) (sm : depth Q ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ p 0 → Pf Δ q 0 → Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (e+d+100) := by
  let R := andF p q
  let Δ := R :: Γ.map (rename Fin.succ)
  have a : Pf Δ R 0 := get List.mem_cons_self
  have r : price R ≤ Strong.K := fit (by rw [depth_ex] at s; exact Nat.le_of_add_right_le s)
  have b := go (Δ:=q :: p :: Δ) (fun _ i => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem i))))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have w := (b.inlineProof (extra p (a.right r))).inlineProof (a.left r)
  exact pad (t.exE (q:=Q) w (room s) (room (sm.trans (by decide)))) (by omega)

private theorem pair (A : Base Γ) (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512) :
    Pf Γ (ex (andF (number 0) (pairF x.succ i.succ 0))) 4100 := by
  let P := number x
  let R := number i
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) R)
  have a := (A.map j).facts.data.pairAt (x:=x) (y:=i)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  rw [DecoderArithmetic.Values.value,DecoderArithmetic.Values.asPair] at a
  have b := a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((b.inlineProof (extra P ni)).inlineProof nx) (by decide)

theorem withTagOne (A : Base Γ) (ni : Pf Γ (number i) 512) (sm : depth Q ≤ 2000)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
       Force.extend f Γ Δ → ∀ a, Pf Δ (number a) 0 → Pf Δ (tagged 1 a (f i)) 0 →
       Pf Δ (rename f Q) d) : Pf Γ Q (d+10000) := by
  have o := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (Q:=Q) (d:=d+7000) o (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Δ j no eo
  have a := A.map j
  let P := number (0 : Fin (n+1))
  have v := DecoderArithmetic.Values.successorAt (x:=0)
    (a.map (Force.addContext Δ P)).facts.data (AddSeed.get List.mem_cons_self)
  have vv := (v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof no
  refine pad (takeBoth (Q:=rename Fin.succ Q) (d:=d+5300) vv (of_decide_eq_true rfl)
    (by rwa [depth_rename]) ?_) (by omega)
  intro Θ k nt st
  have v0 : Pf Θ (numeralF (Fin.succ 0) 0) 0 := by rw [numeralF]; exact carry k eo
  have one := Rejection.Flag.unitTest v0 (pad st (by decide))
  have l := Force.comp j k
  have h := pair (A.map l) (pad nt (by decide)) (MP.numMap l ni)
  refine pad (takeBoth (Q:=rename Fin.succ (rename Fin.succ Q)) (d:=d+100) h
    (by rw [depth_ex,depth_and,MP.Tag.size,DecoderLookup.numberDepth]; decide)
    (by rw [depth_rename,depth_rename]; exact sm) ?_) (by omega)
  intro Ξ e na pa
  have u := carry e one
  rw [Line.rename_num] at u
  let R := numeralF (Fin.succ (0 : Fin (n+2))) 1
  have tag := Rejection.Gate.taggedAt (Γ:=R :: Ξ) (k:=1) (t:=Fin.succ (0 : Fin (n+2))) (by decide)
    (get List.mem_cons_self) (extra R pa)
  have r := tag.inlineProof u
  let B := tagged 1 0 (Fin.succ ((Fin.succ ∘ Fin.succ) i))
  have y := go (Force.comp l (Force.comp e (Force.addContext Ξ B))) 0
    (extra B na) (get List.mem_cons_self)
  rw [Line.rename_comp,Line.rename_comp]
  exact pad (y.inlineProof r) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
