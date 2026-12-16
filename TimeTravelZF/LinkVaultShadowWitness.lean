import TimeTravelZF.LinkVaultShadowUnpack

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
open Source.Quote Library.Encode
variable {A B : F} {Γ : Ctx}
variable {zs : Term n} {driver : Program 4}
def Checked.quotedWitness (old : Checked Δ driver p i g s (unaryCell 6 d ctx l) ctx pc w xs a book log refs kids vault zs)
    (body : Proof Δ (.eq d (val (form A))))
    (same : Builds Δ (Library.Encode.env Γ) ctx) (pos : Proof Δ (mem ctx (tagTerm 10 d)))
    (child : Proof Δ (provesAt Library.rule l (push d (val (Library.Encode.env (Γ.map F.lift)))))) :
    let y := witnessValue ctx xs d
    let c := lhs (pick ctx kids (tagTerm 10 d))
    Proof Δ (valid (numeric (Env.extended false w (lhs y)) d) c
      (lhs (pick ctx zs (tagTerm 10 d)))) ×
    Guarded Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push d (val (Library.Encode.env (Γ.map F.lift)))) pc (Env.extended false w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (Rows.updated F.lift Γ kids)) vault := by
  have cert := Cert.lookup old.guarded.state.live.certs pos
  have data := Transport.openBody cert (headEq _ _)
  have head := Cert.relabel (tailEq _ _) (.refl _) (Proof.conjRight data)
  have label := openObject body (Proof.conjLeft cert) (lookup old.labels pos)
  have tail := Frozen.objects old.guarded.ok same (lhs (Exit.get ctx xs (tagTerm 10 d)))
  exact ⟨label,old.guarded.state.quotedWitness same pos child,
    insert tail body (Proof.conjLeft head) label,old.guarded.archive⟩

def Checked.quotedNumber (old : Checked Δ driver p i g s (unaryCell 8 d ctx l) ctx pc w xs a book log refs kids vault zs)
    (body : Proof Δ (.eq d (val (form A))))
    (same : Builds Δ (Library.Encode.env Γ) ctx) (pos : Proof Δ (mem ctx (tagTerm 11 d)))
    (child : Proof Δ (provesAt Library.rule l (push d (val (Library.Encode.env (Γ.map F.liftN)))))) :
    let y := numberValueAt ctx xs d
    let c := lhs (pick ctx kids (tagTerm 11 d))
    Proof Δ (valid (numeric (Env.extended true w (lhs y)) d) c
      (lhs (pick ctx zs (tagTerm 11 d)))) ×
    Guarded Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push d (val (Library.Encode.env (Γ.map F.liftN)))) pc (Env.extended true w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (Rows.updated F.liftN Γ kids)) vault := by
  have cert := Cert.lookup old.guarded.state.live.certs pos
  have data := Transport.openNumber cert (headEq _ _)
  have head := Cert.relabel (tailEq _ _) (.refl _) (Proof.conjRight data)
  have label := openNumber body (Proof.conjLeft cert) (lookup old.labels pos)
  have tail := Frozen.numbers old.guarded.ok same (lhs (Exit.get ctx xs (tagTerm 11 d)))
  exact ⟨label,old.guarded.state.quotedNumber same pos child,
    insert tail body (Proof.conjLeft head) label,old.guarded.archive⟩
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
