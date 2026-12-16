import TimeTravelZF.LinkVaultShadowSave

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
variable {zs shelf : Term n} {driver : Program 4}
structure Tracked (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs kids vault zs shelf : Term n) where
  current : Checked Δ driver p i g s x ctx pc w xs a book log refs kids vault zs
  history : Proof Δ (Storage.valid log vault shelf)

def Tracked.start (driver : Program 4) (p : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    let N := (source driver).budget p
    Tracked Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero .zero .zero .zero :=
  ⟨Shadow.start driver p ok,Storage.empty⟩

def Tracked.quotedCut (old : Tracked Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids vault zs shelf)
    (quoted : Proof Δ (.eq f (val (form A))))
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (right : Proof Δ (provesAt Library.rule r (deniedCtx f ctx))) :
    let N := (source driver).budget p
    Tracked Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (Links.add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) (snoc vault kids) (push (cutLabel w f) zs) (snoc shelf zs) :=
  ⟨old.current.quotedCut quoted left right,
    Storage.store _ _ _ _ _ _ _ _ _ old.history old.current.labels⟩

def Tracked.restrict (old : Tracked Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a book log refs kids vault zs shelf)
    (sub : Proof Δ (Travel.sub h ctx)) (child : Proof Δ (provesAt Library.rule l h)) :
    let N := (source driver).budget p
    Tracked Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) book log (Reindex.subset ctx h refs)
      (Reindex.subset ctx h kids) vault (Reindex.subset ctx h zs) shelf :=
  ⟨old.current.restrict sub child,old.history⟩

def Tracked.quotedUnpack (old : Tracked Δ driver p i g s (unaryCell 3 d ctx l) ctx pc w xs a book log refs kids vault zs shelf)
    (left : Proof Δ (.eq (fst d) (val (form A)))) (right : Proof Δ (.eq (snd d) (val (form B))))
    (hit : Proof Δ (mem ctx (tagTerm 9 d)))
    (child : Proof Δ (provesAt Library.rule l (push (fst d) (push (snd d) ctx)))) :
    let c := pick ctx kids (tagTerm 9 d)
    Tracked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push (fst d) (push (snd d) ctx)) pc w (projected ctx xs d)
      (annotations c a) book log (pointers c refs) (trees c kids) vault (trees (pick ctx zs (tagTerm 9 d)) zs) shelf :=
  ⟨old.current.quotedUnpack left right hit child,old.history⟩

def Tracked.numberStep (old : Tracked Δ driver p i g s (unaryCell 8 d ctx l) ctx pc w xs a book log refs kids vault zs shelf)
    (body : Proof Δ (.eq d (val (form A))))
    (same : Builds Δ (Library.Encode.env Γ) ctx) (pos : Proof Δ (mem ctx (tagTerm 11 d)))
    (child : Proof Δ (provesAt Library.rule l (push d (val (Library.Encode.env (Γ.map F.liftN)))))) :
    let y := numberValueAt ctx xs d
    let c := lhs (pick ctx kids (tagTerm 11 d))
    Tracked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push d (val (Library.Encode.env (Γ.map F.liftN)))) pc (Env.extended true w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (Rows.updated F.liftN Γ kids)) vault (push (lhs (pick ctx zs (tagTerm 11 d))) zs) shelf :=
  ⟨old.current.numberStep body same pos child,old.history⟩

def Tracked.objectStep (old : Tracked Δ driver p i g s (unaryCell 6 d ctx l) ctx pc w xs a book log refs kids vault zs shelf)
    (body : Proof Δ (.eq d (val (form A))))
    (same : Builds Δ (Library.Encode.env Γ) ctx) (pos : Proof Δ (mem ctx (tagTerm 10 d)))
    (child : Proof Δ (provesAt Library.rule l (push d (val (Library.Encode.env (Γ.map F.lift)))))) :
    let y := witnessValue ctx xs d
    let c := lhs (pick ctx kids (tagTerm 10 d))
    Tracked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push d (val (Library.Encode.env (Γ.map F.lift)))) pc (Env.extended false w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (Rows.updated F.lift Γ kids)) vault (push (lhs (pick ctx zs (tagTerm 10 d))) zs) shelf :=
  ⟨old.current.objectStep body same pos child,old.history⟩
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
