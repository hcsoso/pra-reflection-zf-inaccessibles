import TimeTravelZF.LinkVaultBookRows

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
namespace Rows
open Library.Encode Source.Quote

structure Pack (Δ : List (Formula n)) (N p s log ctx xs a refs kids : Term n) where
  ann : Proof Δ (aligned Annotation.test (world N p s) ctx xs a)
  links : Proof Δ (availableNow log ctx a refs)
  certs : Proof Δ (covers (world N p s) (scope log) ctx xs kids)

def Pack.move (old : Pack Δ N p s log ctx xs a refs kids)
    (eg : Proof Δ (.eq ctx g)) (ex : Proof Δ (.eq xs x)) (ea : Proof Δ (.eq a t))
    (er : Proof Δ (.eq refs r)) (ec : Proof Δ (.eq kids c)) :
    Pack Δ N p s log g x t r c :=
  ⟨Rows.rewrite eg ex ea old.ann,Rows.rewrite eg ea er old.links,Rows.rewrite eg ex ec old.certs⟩

def Pack.expose (old : Pack Δ N p s log (push f ctx) xs a refs kids) :
    Pack Δ N p s log (push f ctx) (push (hd xs) (tl xs)) (push (hd a) (tl a))
      (push (hd refs) (tl refs)) (push (hd kids) (tl kids)) :=
  old.move (.refl _) (decompose (.conjLeft old.ann)) (decompose (.conjLeft (.conjRight old.ann)))
    (decompose (.conjLeft (.conjRight old.links))) (decompose (.conjLeft (.conjRight old.certs)))

def Pack.drop (old : Pack Δ N p s log (push f ctx) (push x xs) (push t a) (push r refs)
    (push c kids)) : Pack Δ N p s log ctx xs a refs kids :=
  ⟨tail old.ann,tail old.links,tail old.certs⟩

def certHead (h : Proof Δ (covers s w (push f ctx) (push x xs) (push c kids))) :
    Proof Δ (Cert.valid s w f x c) := by
  have e := (Test.correct _ freeRow).take ((rowEq _ _ _ _ _).symmEq.eqTrans (firstRow h))
  rw [instRow] at e
  exact e

def Pack.restore (old : Pack Δ N p s log (push f ctx) xs a refs kids)
    (tailPack : Pack Δ N p s log g (tl xs) (tl a) (tl refs) v)
    (same : Proof Δ (compatible f h)) :
    Pack Δ N p s log (push h g) xs a refs (push (Retype.tree (hd kids) h) v) := by
  have e := old.expose
  have ann := Archive.retarget (weak same) (firstRow e.ann)
  have link := Retype.link same (firstRow e.links)
  have cert := Retype.retype (certHead e.certs) same
  have pack : Pack Δ N p s log (push h g) (push (hd xs) (tl xs)) (push (hd a) (tl a))
      (push (hd refs) (tl refs)) (push (Retype.tree (hd kids) h) v) :=
    ⟨Inputs.extend tailPack.ann ann,Inputs.extend tailPack.links link,addHead tailPack.certs cert⟩
  exact pack.move (.refl _) (decompose (.conjLeft old.ann)).symmEq
    (decompose (.conjLeft (.conjRight old.ann))).symmEq
    (decompose (.conjLeft (.conjRight old.links))).symmEq (.refl _)
end Rows
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
