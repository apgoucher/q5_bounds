import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryClosure
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableOutput
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailCloseBind

/-! # Entering the four auxiliary checks of a unary scan

Opening the four bounded quantifiers preserves the original table
registers. The comparison at depth zero supplies the literal and the
strict radius bound used by the auxiliary rows.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Logic.Special.Counter (Output)
open Row.Unary.Alignment.Finite (Compressed)
open Recognize (site)

variable {n m : Nat} {B : SortContext sig}

structure ExtraFrame (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (L R a b x y : Fin n) : Prop where
  out : ∃ l M c v N U T D head, Output Γ t f L R l M c v ∧ MP.Context Γ U ∧
    Compressed Γ head U T D N l M v
  radius : Tree Γ t.slots f t.reg (.var 14) R 3
  ta : Tree Γ t.slots f t.reg (.var 16) a 3
  tb : Tree Γ t.slots f t.reg (.var 17) b 3
  tx : Tree Γ t.slots f t.reg (.var 18) x 3
  ty : Tree Γ t.slots f t.reg (.var 19) y 3
  nz : ∃ z, Tree Γ t.slots f t.reg (.lit 0) z 3 ∧ Strong.Pf Γ (.mem z R) (2^231)

def Extra (p : P) : Prop :=
  ∀ {n m : Nat} {B : SortContext sig} {Γ : List (HF.Formula n)}
    {t : Stage B m} {f : Fin m → Fin n} {L R a b x y : Fin n},
    ExtraFrame Γ t f L R a b x y → Fits Γ (t.view f p) (2^232+2^226)

theorem fromExtra (p : P) (run : Extra p) : ChecksFor (Stage.loop4 p) := by
  intro n Γ f head c d v i k N R l C M w u L Z l₀ D M₀ a₀ r bounded _ _ small _
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v i k a₀ r) R l C M
  have lim : check.Limit σ L := by
    have h := ((((Trail.onPath L Z (f 12) l₀ D M₀).push (f 11) 5).push
      (f 6) 6).push (f 5) 7).push (f 4) 8
    have w := ((((((h.push c 9).push d 10).push v 12).push i 13).push k 21).push a₀ 22).push r 23
    exact (((w.push R 14).push l 2).push C 3).push M 4
  refine Fits.pad (Stage.fourChecks (d:=2^232+2^226) lim ?_) (by decide)
  intro m Δ g j a b x y ha hb hx hy
  have recd := u.map j
  have A := lookupBase.map recd.scope
  have G := decoderGround.map recd.scope
  have ctx : MP.Context Δ (g (f (site 2))) :=
    ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),Strong.pad G.site.region (by decide),
     fun q h => A.closed q (.tail _ h)⟩
  obtain ⟨_,_,wide⟩ := recd.range
  let ρ := Stage.args4 (g ∘ σ) a b x y
  have out : Output Δ check.four ρ (g L) (g R) (g l) (g M) (g C) (g w) :=
    ⟨A,((((lim.map g).push a 16).push b 17).push x 18).push y 19,
      ⟨(.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩,⟨(.there (.there (.there (.there (.there .here))))),rfl,rfl⟩,⟨(.there (.there (.there (.there .here)))),rfl,rfl⟩,
      AddSeed.pad recd.size (by decide),AddSeed.pad recd.factor (by decide),
      AddSeed.pad recd.value (by decide),AddSeed.pad (bounded.map j).nl (by decide),
      small.map j,recd.succ,recd.length⟩
  exact run (t:=check.four) (f:=ρ) (L:=g L) (R:=g R) (a:=a) (b:=b) (x:=x) (y:=y)
    ⟨⟨g l,g M,g C,g w,g N,g (f (site 2)),g (f (site 4)),g (f (site 3)),head,
       out,ctx,recd.data⟩,
     .reg ⟨(.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩ wide.span.nr,
     .reg ⟨(.there (.there (.there .here))),rfl,rfl⟩ ha.num.arithmetic,
     .reg ⟨(.there (.there .here)),rfl,rfl⟩ hb.num.arithmetic,
     .reg ⟨(.there .here),rfl,rfl⟩ hx.num.arithmetic,
     .reg ⟨.here,rfl,rfl⟩ hy.num.arithmetic,
     ⟨g v,.lit wide.span.nz (by decide) wide.span.zero,wide.term.enlarge (by decide) (by decide)⟩⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
