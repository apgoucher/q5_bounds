import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSemanticBridge
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseBind
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEntry

/-! # A live arithmetic table for the answer checks

The term and formula tests start in the same frame. Each new argument
is installed above the slots holding the length, value and multiplier.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

def entryF (k : Nat) (W x a b : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 W.succ) (index k 0 x.succ a.succ b.succ))

theorem entryMap (g : Fin n → Fin o) :
    rename g (entryF k W x a b) = entryF k (g W) (g x) (g a) (g b) := by
  rw [entryF,Line.rename_ex,Line.rename_and,indexMap,rename]
  rfl

theorem entrySize (hk : k ≤ 1) (W x a b : Fin n) :
    depth (entryF k W x a b) ≤ 190 := by
  have h := indexSize hk (0 : Fin (n+1)) x.succ a.succ b.succ
  rw [entryF,depth_ex,depth_and,depth]
  omega

theorem entered (hk : k ≤ 1) (addr : Address Γ k i x a b h r w)
    (hit : Pf Γ (.mem i W) d) : Pf Γ (entryF k W x a b) (max d 132 + 36) := by
  have out : Fits Γ (entryF k W x a b) (max d 132 + 36) := by
    unfold entryF
    apply Fits.some i
    rw [Line.rename_and,rename,indexMap]
    exact (done hit).and (done (addr.read hk))
  exact out ((entrySize hk ..).trans (by decide))

structure Frame (Γ : List (HF.Formula n)) (good : HF.Formula 1) (W L l M v c : Fin n)
    (t : Stage C m) (f : Fin m → Fin n) : Prop where
  base : Base Γ
  ready : Bounded Γ good W l
  nL : AddSeed.Pf Γ (number L) 0
  nm : AddSeed.Pf Γ (number M) 0
  nc : AddSeed.Pf Γ (number c) 0
  step : AddSeed.Pf Γ (successor v c) 0
  ll : AddSeed.Pf Γ (.mem l L) 0
  lc : AddSeed.Pf Γ (.mem c L) 0
  laws : Pf Γ (TableInduction.rows member (fun _ => W) l M v) 0
  lim : t.Limit f L
  rl : Register t f 2 l
  rc : Register t f 3 c
  rm : Register t f 4 M

theorem Frame.map (B : Frame Γ good W L l M v c t f) (e : Force.extend g Γ Δ) :
    Frame Δ good (g W) (g L) (g l) (g M) (g v) (g c) t (g ∘ f) := by
  have h := carry e B.laws
  rw [TableInduction.renameRows] at h
  exact ⟨B.base.map e,B.ready.map e,num e B.nL,num e B.nm,num e B.nc,
    DecoderArithmetic.Values.succMap e B.step,DecoderArithmetic.Values.carry e B.ll,
    DecoderArithmetic.Values.carry e B.lc,h,B.lim.map g,B.rl.map g,B.rc.map g,B.rm.map g⟩

theorem Frame.push (B : Frame Γ good W L l M v c t f) (x : Fin n) (hj : 4 < j) :
    Frame Γ good W L l M v c (t.push j) (Fin.cases x f) :=
  ⟨B.base,B.ready,B.nL,B.nm,B.nc,B.step,B.ll,B.lc,B.laws,B.lim.push x j,
    B.rl.push x (by omega),B.rc.push x (by omega),B.rm.push x (by omega)⟩

/-- This proof obligation is independent of all registers of the original
request. The table encodes the meaning of each positive numerical row. -/
def Check (good : HF.Formula 1) (p : P) (d : Nat) : Prop :=
  ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {W L l M v c : Fin n},
    Frame Γ good W L l M v c t f → Fits Γ (t.view f p) d

theorem Check.both (u : Check good p d) (s : Check good q e) :
    Check good (.both p q) (max d e + 24) :=
  fun B => Stage.both (u B) (s B)

theorem Check.pad (u : Check good p d) (de : d ≤ e) : Check good p e :=
  fun B => (u B).pad de

theorem tests {Ω : List (HF.Formula 1)} {G : HF.Formula 1}
    (terms : Check good MatrixEval.Table.testTerms (2^243))
    (formulas : Check good MatrixEval.Table.testFormulas (2^243)) :
    Tests Ω G good := by
  intro n Γ ρ x z p u a ν i core nX nr w nw m Δ f e W l bound
    k Θ g j L M v c nL nM nv nc step ll lc _ packed
  let cells' := cells (g (f (ρ 6))) (g (f x)) (g (f (ρ 3))) (g (f w)) L (g l) c M
  have B : Frame Θ good (g W) L (g l) M v c scan cells' :=
    ⟨core.book.basis.map (Force.comp e j),bound.map j,nL,nM,nc,step,ll,lc,packed,
      scanLimit ..,⟨.there (.there .here),rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩⟩
  exact ⟨terms B,formulas B⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
