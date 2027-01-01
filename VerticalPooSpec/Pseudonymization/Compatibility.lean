import VerticalPooSpec.Data.Relation

/-!
The token-recipe comparison is expressed directly in Cedar's expression AST.
Tenant admission, grant provenance, and actual cryptographic key possession
remain independent controls.
-/

namespace VerticalPooSpec.Pseudonymization

open Cedar.Spec

structure TokenRelation where
  source : Expr
  target : Expr

def TokenRelation.sameRecipe (relation : TokenRelation) : Expr :=
  .and (VerticalPooSpec.Data.sameAttribute relation.source relation.target "mode")
    (.and (VerticalPooSpec.Data.sameAttribute relation.source relation.target "scope")
      (.and (VerticalPooSpec.Data.sameAttribute relation.source relation.target "keyDomain")
        (.and (VerticalPooSpec.Data.sameAttribute relation.source relation.target "tokenKeyVersion")
          (VerticalPooSpec.Data.sameAttribute relation.source relation.target "transformVersion"))))

end VerticalPooSpec.Pseudonymization
