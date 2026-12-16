import TimeTravelZF.LinkVaultBookShift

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
open Library Library.Encode Source.Quote
variable {driver : Program 4} {R : Formula n} {idx o m : Nat} {path : List Bool} {Γ : Ctx}

def State.shiftQuoted (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (same : Builds Δ (Encode.env Γ) ctx) :
    Rows.Pack Δ ((source driver).budget p) p (board ((source driver).budget p) g s) log
      (val (Encode.env (Γ.map F.lift))) xs a refs (Rows.updated F.lift Γ kids) := by
  have run := old.live.state.run
  have base : Rows.Pack Δ ((source driver).budget p) p (board ((source driver).budget p) g s)
      log ctx xs a refs kids :=
    ⟨Annotation.draw (index s g) .zero run.state.checked.inputs,run.active,
      drawList (index s g) .zero old.live.certs⟩
  exact Rows.shift F.lift (fun A => Signature.objects A Nat.succ) Γ
    (base.move same.symmEq (.refl _) (.refl _) (.refl _) (.refl _))

def State.quotedWitness (old : State Δ driver p i g s (unaryCell 6 d ctx l) ctx pc w xs a book log refs kids vault)
    (same : Builds Δ (Encode.env Γ) ctx) (pos : Proof Δ (mem ctx (tagTerm 10 d)))
    (child : Proof Δ (provesAt Library.rule l (push d (val (Encode.env (Γ.map F.lift)))))) :
    let y := witnessValue ctx xs d
    let c := lhs (pick ctx kids (tagTerm 10 d))
    State Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push d (val (Encode.env (Γ.map F.lift)))) pc (Env.extended false w (lhs y))
      (push (rhs y) xs) (push (note c) a) book log (push (pointer c) refs)
      (push c (Rows.updated F.lift Γ kids)) vault := by
  have run := old.live.state.run
  let y := witnessValue ctx xs d
  have opened : Opened Δ driver p (.unary .succ i) (moveList g s)
      (board ((source driver).budget p) g s) l (push d (val (Encode.env (Γ.map F.lift))))
      pc (Env.extended false w (lhs y)) (push (rhs y) xs) book log :=
    ⟨witnessReady run.state.checked.state,child,Ledger.draw (index s g) .one run.state.pages,
      run.history,old.live.state.sites⟩
  have oldRows := old.shiftQuoted same
  have sourceCert := Cert.lookup (drawList (index s g) .zero old.live.certs) pos
  have data := Transport.openBody sourceCert (headEq _ _)
  have head := relabel (tailEq _ _) (.refl _) (Proof.conjRight data)
  have info := Cert.read head
  have rows := Inputs.extend oldRows.ann (Proof.conjLeft info)
  have links := Inputs.extend oldRows.links (Proof.conjLeft (Proof.conjRight info))
  exact ⟨⟨opened.finish rows links,addHead oldRows.certs head⟩,draw (index s g) .one old.saved⟩

def atObjectWitness (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) (A : F) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.witness A u,o,m,Γ⟩)
    (ok : (Tree.witness A u).check o m Γ = true) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have shape := Encode.one 6 ea same (Encode.ident (addr u (A :: Γ.map F.lift)))
  have active := (old.extend test).rewrite (eq.eqTrans shape)
  have hit := memberBridge (presentAt same ok.1 (Encode.tag 10 ea))
  have child := Encode.accept (Δ := test :: Δ) lt (h.append (.obj .here))
  exact .impIntro (step (active.quotedWitness (Γ := Γ) same hit
    (transport (.refl _) (cons ea (Encode.ident (Encode.env (Γ.map F.lift)))).symmEq child)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
