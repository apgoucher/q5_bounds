import Q5Bounds.Q5.Lower.Frontend.ForcingJointProof
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels

/-! # Bounding an early row at a regular head, using the given level -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Term (consistentF rowF hasF)
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}

open Rank
open Q5Bounds.Frontend.SetProof.Decide
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Rank.atLayers from Q5Bounds.Q5.Lower.Frontend.CodeRowRank
open private readType from Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped
variable {L : Fin n}

private theorem roomAt {k : Nat} (h : CheckRank.Frame Γ t L) (steps : Rank.Steps Γ c s k)
    (i : Pf Γ (.mem s t) 24) (w : Fin n) (l : Nat)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m},
      Force.extend σ Γ Δ → CheckRank.Frame Δ (σ t) (σ L) → ∀ r, Rank.Steps Δ (σ c) r (k+l) →
      Pf Δ (.mem r (σ t)) 24 → Pf Δ (inLevelF (σ w) (σ t)) (2^120)) :
    Pf Γ (inLevelF w t) (2^120 + 48*l) := by
  induction l generalizing n k with
  | zero =>
    have idMap : Force.extend id Γ Γ := by
      intro p hp
      rwa [renameId]
    rw [Nat.mul_zero,Nat.add_zero]
    exact run (σ:=id) (Δ:=Γ) idMap h s steps i
  | succ l ih =>
    let P := andF (.mem s.succ 0) (.mem 0 t.succ)
    have hit := h.limit i
    have f := added P Γ
    have top := h.map f
    have st := (steps.map f).next hit.opened.left.pf (top.below hit.opened.right.pf)
    apply pad (d:=max 99 (2^120 + 48*l)+48) _ (by omega)
    refine hit.elim (e:=2^120 + 48*l) ?_ (small (dep_in ..))
    rw [renIn]
    apply done
    apply ih (n:=n+1) (k:=k+1) (w:=w.succ) top st hit.opened.right.pf
    intro m Δ σ g t' r b p
    rw [show k+1+l = k+l.succ by omega] at b
    exact run (σ:=σ ∘ Fin.succ) (Δ:=Δ) (Force.comp f g) t' r b p

private theorem finishAt (h : Layer Γ t) (steps : Rank.Steps Γ c b 4) (i : Pf Γ (.mem b t) 24)
    (r : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (k : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^120) := by
  cases steps with
  | next three i₃ d₄ =>
    cases three with
    | next two i₂ d₃ =>
      cases two with
      | next one i₁ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          exact Rank.atLayers d₁ d₂ d₃ d₄ h first i₁ i₂ i₃ i r l m k

private theorem regularRow (k : CheckRank.Frame Γ t L)
    (i : Pf Γ (.mem c t) 0) (h : Hit Γ (rowF w c j y a) 0) (l : Pf Γ (.mem j c) 0)
    (m : Pf Γ (inLevelF y c) 0) (u : Pf Γ (inLevelF a c) 0) :
    Pf Γ (inLevelF w t) (2^148) := by
  apply pad (d:=2^120+48*4) _ (by decide)
  apply roomAt k Rank.Steps.nil (pad i (by decide)) w 4
  intro m' Δ σ f top r steps j'
  have v : Hit Δ (ex (level (σ t).succ 0)) 600 := by
    have size : depth (ex (level (σ t).succ 0)) ≤ 430 := by
      have q := levelDepth (σ t).succ 0
      rw [depth_ex]
      omega
    refine ⟨?_,size⟩
    apply pad (d:=36) _ (by decide)
    refine Goal.witness (P:=level (σ t).succ 0) (σ L) ?_ size
    rw [renLevel]
    exact done top.lev
  have a₀ : Layer Δ (σ t) := ⟨top.ground,pad (ordOfReg top.reg) (by decide),v⟩
  exact finishAt a₀ steps j' (h.map f) (Force.carry f l) (carryIn f m) (carryIn f u)

private theorem typedRank (k : CheckRank.Frame Γ t L)
    (h : Hit Γ (typed w c j y a) 0) (m : Pf Γ (.mem c t) (2^80+11)) :
    Pf Γ (inLevelF w t) (2^148+15) := by
  let A := HF.Formula.mem c t
  let B := rowF w c j y a
  let C := HF.Formula.mem j c
  let D := inLevelF y c
  let E := inLevelF a c
  have f := ((((k.ground.push A).push B).push C).push D).push E
  have r := extra E (extra D (extra C (extra B (extra A k.reg))))
  have l := extra E (extra D (extra C (extra B (extra A k.lev))))
  have frame := CheckRank.Frame.mk f r l
  have q := regularRow (w:=w) (c:=c) (j:=j) (y:=y) (a:=a) frame
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    ⟨get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),h.left.size⟩
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := (done q).imp.imp.imp.imp.imp
  have b := h.right.right

  have x := dep_in y c
  have s := dep_in a c
  have i := dep_in w t
  have u : depth B ≤ 64 := of_decide_eq_true rfl
  have v : depth E ≤ 60 := s
  have t₀ : depth D ≤ 60 := x
  have j := z (by simp only [A,C,depth]; omega)
  exact ap (ap (ap (ap (ap j m) h.left.pf) b.left.pf) b.right.left.pf) b.right.right.pf

theorem earlyRow (k : CheckRank.Frame Γ t L) (x₀ : Hit Γ (raw x) 72)
    (lt : Pf Γ (.mem c t) 0) (h : Hit Γ (rowF w c j y b) 24) (i : Pf Γ (.mem w x) 24) :
    Pf Γ (inLevelF w t) (2^148+306) := by
  apply readType (d:=2^148+15) (x₀.typeAt i) (small (dep_in w t))
  intro m Δ f ext u j₀ y₀ v typed
  have r := k.map ext
  have eq := r.ground.equality
  have s := rowIndex (c:=f c) (i:=f j) (y:=f y) (a:=f b) eq (h.map ext) typed.left
  have z := ap (eq.mem s (eq.refl (f t))) (Force.carry ext lt)
  rw [renIn]
  exact typedRank r typed z

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint
end
