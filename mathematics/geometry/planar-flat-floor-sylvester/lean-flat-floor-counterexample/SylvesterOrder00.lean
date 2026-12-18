import SylvesterOrderBase
import SylvesterBatch00
namespace Sylvester
set_option maxRecDepth 12000
theorem order00 : certified 0 14168 batch00 := by
  constructor <;> decide +kernel
theorem len00 : batch00.length = 512 := by decide +kernel
end Sylvester
