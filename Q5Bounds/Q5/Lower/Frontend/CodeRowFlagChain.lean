import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueRows
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagNativeAddress
/-! # Decoding the modulus and product as a chain of equations -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod Line.rename_plus
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {M q D s v u w : Fin n}

open MP.Witness.Reach.Pure (address addressMap)
open MP.Witness.Reach (num)

open private Flag.readTwo from Q5Bounds.Q5.Lower.Frontend.CodeRowFlagIndex
open private MP.Witness.Reach.Pure.modShape MP.Witness.Reach.Pure.rowAt
  MP.Witness.Reach.Pure.successorAddress
  from Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulusOpen
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

structure Chain (Γ : List (HF.Formula n)) (a M q D z s v u w : Fin n) (d : Nat) : Prop where
  na : Pf Γ (number a) d
  nM : Pf Γ (number M) d
  nq : Pf Γ (number q) d
  nD : Pf Γ (number D) d
  addr : Pf Γ (address a z) d
  sz : Pf Γ (successor z s) d
  ms : Pf Γ (prodF M s v) d
  sv : Pf Γ (successor v u) d
  qm : Pf Γ (prodF q u w) d
  sw : Pf Γ (successor w D) d

theorem Chain.map (c : Chain Γ a M q D z s v u w d) (g : Force.extend f Γ Δ) :
    Chain Δ (f a) (f M) (f q) (f D) (f z) (f s) (f v) (f u) (f w) d := by
  have i := carry g c.addr
  have j := carry g c.ms
  have k := carry g c.qm
  rw [addressMap] at i
  rw [Line.rename_prod] at j k
  exact ⟨num g c.na,num g c.nM,num g c.nq,num g c.nD,i,
    carry g c.sz,j,carry g c.sv,k,carry g c.sw⟩

theorem slot {P R : HF.Formula (n+1)} (g : Pf Γ (ex (andF P R)) d)
    (sp : depth (ex (andF P R)) ≤ 2000) (sq : depth Q ≤ 2^50)
    (go : ∀ {Θ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Θ →
      Pf Θ P 24 → Pf Θ R 24 → depth P ≤ 2000 → Pf Θ (rename Fin.succ Q) h) :
    Pf Γ Q (max d h + 48) := by
  let U := andF P R
  have b : Pf (U :: Γ.map (rename Fin.succ)) U 0 := get List.mem_cons_self
  refine g.exE (p:=U) ?_ (Strong.room (sp.trans (by decide))) (by unfold price Strong.K;omega)
  rw [depth_ex] at sp
  have p := Strong.fit (p:=andF P R) (by omega)
  rw [depth_and] at sp
  exact go (Strong.bind _ _) (b.left p) (b.right p) (by omega)

private theorem changeArg (A : Base Γ) (e : Pf Γ (.eq x M) 24)
    (g : Pf Γ (prodF x s v) 48) : Pf Γ (prodF M s v) 4096 := by
  have he : Order.AtRank.Agree Strong.K Γ (three x s v) (three M s v) 29 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun k => k.elim0))
    · exact ⟨pad e (by decide), Order.AtRank.symm (by decide) A.eq e⟩
    · have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq s
      exact ⟨pad r (by decide),pad r (by decide)⟩
    have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq v
    exact ⟨pad r (by decide),pad r (by decide)⟩
  have u := Order.AtRank.congr A.eq (prodF 0 1 2) (by rw [Unpair.prodDepth]; decide)
    _ _ he (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at u
  exact pad (Strong.ap u g) (by decide)

theorem openChain (A : Base Γ) (na : Pf Γ (number a) 512)
    (nD : Pf Γ (number D) 512) (nM : Pf Γ (number M) 512) (nq : Pf Γ (number q) 48)
    (v : Pf Γ (value a M q D) 572) (sm : depth Q ≤ 2^50)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z s v u w, Chain Δ (f a) (f M) (f q) (f D) z s v u w 4096 →
      Pf Δ (rename f Q) h) : Pf Γ Q (h+4000) := by
  refine pad (slot (h:=h+3000) v ((valueSize ..).trans (by decide)) sm ?_) (by omega)
  intro Θ i r sw sr
  refine pad (slot (h:=h+2000) r sr (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro Ξ j b qm sb
  rw [MP.Witness.Reach.Pure.modShape] at b sb
  refine pad (slot (h:=h+1000) b sb (by simp only [depth_rename]; exact sm) ?_) (by omega)
  intro Λ k row sv srow
  refine pad (Flag.readTwo (h:=h+500) row srow (by simp only [depth_rename]; exact sm) ?_) (by omega)
  intro Τ l eq sa ms _ ssa
  refine pad (slot (h:=h) sa ssa (by simp only [depth_rename]; exact sm) ?_) (by omega)
  intro Ω g az sz _
  have lg := Force.comp l g
  have kg := Force.comp k lg
  have jg := Force.comp j kg
  have ig := Force.comp i jg
  have qm' := carry kg qm
  have ms' := carry g ms
  rw [Line.rename_prod] at qm' ms'
  have fixed := changeArg (x:=2) (s:=1) (v:=3) (M:=M.succ.succ.succ.succ.succ.succ)
    (A.map ig) (carry g eq) ms'
  simp only [Line.rename_comp]
  have out := body ig 0 1 3 4 5
    ⟨pad (num ig na) (by decide),pad (num ig nM) (by decide),pad (num ig nq) (by decide),
      pad (num ig nD) (by decide),pad az (by decide),pad sz (by decide),fixed,
      pad (carry lg sv) (by decide),pad qm' (by decide),pad (carry jg sw) (by decide)⟩
  exact out

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
