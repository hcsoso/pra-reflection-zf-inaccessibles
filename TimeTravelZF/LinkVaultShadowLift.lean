import TimeTravelZF.LinkVaultShadowShift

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
def Checked.objectStep (old : Checked Δ driver p i g s (unaryCell 6 d ctx l) ctx pc w xs a book log refs kids vault zs)
    (body : Proof Δ (.eq d (val (form A))))
    (same : Builds Δ (Library.Encode.env Γ) ctx) (pos : Proof Δ (mem ctx (tagTerm 10 d)))
    (child : Proof Δ (provesAt Library.rule l (push d (val (Library.Encode.env (Γ.map F.lift)))))) :
    let y := witnessValue ctx xs d
    let c := lhs (pick ctx kids (tagTerm 10 d))
    Checked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push d (val (Library.Encode.env (Γ.map F.lift)))) pc (Env.extended false w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (Rows.updated F.lift Γ kids)) vault (push (lhs (pick ctx zs (tagTerm 10 d))) zs) := by
  have out := old.quotedWitness body same pos child
  exact ⟨out.2, add (old.shift same F.lift (fun A => Signature.objects A Nat.succ)
    (fun A => Library.Partial.objectLift w _ A)) out.1⟩

def Checked.numberStep (old : Checked Δ driver p i g s (unaryCell 8 d ctx l) ctx pc w xs a book log refs kids vault zs)
    (body : Proof Δ (.eq d (val (form A))))
    (same : Builds Δ (Library.Encode.env Γ) ctx) (pos : Proof Δ (mem ctx (tagTerm 11 d)))
    (child : Proof Δ (provesAt Library.rule l (push d (val (Library.Encode.env (Γ.map F.liftN)))))) :
    let y := numberValueAt ctx xs d
    let c := lhs (pick ctx kids (tagTerm 11 d))
    Checked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push d (val (Library.Encode.env (Γ.map F.liftN)))) pc (Env.extended true w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (Rows.updated F.liftN Γ kids)) vault (push (lhs (pick ctx zs (tagTerm 11 d))) zs) := by
  have out := old.quotedNumber body same pos child
  exact ⟨out.2, add (old.shift same F.liftN (fun A => Signature.numbers A nextVar)
    (fun A => Library.Partial.numberLift w _ A)) out.1⟩
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
